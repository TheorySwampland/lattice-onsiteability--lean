import Onsiteability.PeriodicCut

/-!
# Exact periodic descent to local observables

A large centered torus computes the same answer on the whole finite local algebra
of the patch. The volume threshold is chosen before the operator, and scalar
phases are retained until after the finite cutoffs have been compared.
-/

noncomputable section
namespace Onsiteability

/-- Ordered list of actual operators in each layer. -/
def entries (C : Circuit) : List (List Op) :=
  C.map (fun l ↦ l.map (fun g ↦ g.op.val))

/-- Erase the support information after selecting exactly the desired gates. -/
def chosen (D : Finset Site) (l : List RawGate) : List Op :=
  (l.filter (retained D)).map Prod.snd

theorem entries_value (C : Circuit) :
    (value C).val = ((entries C).map List.prod).prod := by
  change (unitary Op).subtype ((C.map layerValue).prod) = _
  rw [map_list_prod, List.map_map, entries, List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun l _ ↦ ?_
  change (unitary Op).subtype ((l.map Gate.op).prod) = _
  rw [map_list_prod, List.map_map]
  rfl

theorem entries_cutoff {N L : ℕ} {net : Site → Region} {arena : Set Site} {C : Circuit}
    (hv : ValidCircuit net arena L N C) (D : Finset Site) :
    entries (cutoff D C) = (raw C).map (chosen D) := by
  rw [entries, cutoff, raw, List.map_map, List.map_map]
  apply List.map_congr_left
  intro l hl
  change (l.filter (fun g ↦ decide (g.support ⊆ D))).map (fun g ↦ g.op.val) =
    ((l.map gatePair).filter (retained D)).map Prod.snd
  rw [List.filter_map, List.map_map]
  have he : l.filter (fun g ↦ decide (g.support ⊆ D)) =
      l.filter (retained D ∘ gatePair) := by
    apply List.filter_congr
    intro g hg
    simp [retained, gatePair, (hv.2 l hl).2 g hg |>.1]
  rw [he]
  rfl

theorem entries_commute {N L : ℕ} {net : Site → Region} {arena : Set Site}
    (hs : Separated net) {C : Circuit} (hv : ValidCircuit net arena L N C)
    {l : List Op} (hl : l ∈ entries C) : l.Pairwise Commute := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  rw [List.pairwise_map]
  have h := (hv.2 k hk).commutes hs
  rw [List.pairwise_map] at h
  exact h.imp fun {_ _} he ↦ congrArg Subtype.val he.eq

/-- A valid circuit's cut list of entries is precisely the periodized list. -/
theorem cutoff_entries {c : Cell} {r : Rule c} {L N : ℕ} {C : Circuit}
    (hv : ValidCircuit c.net (torus L) L N C) (he : raw C = instantiate L r)
    (D : Finset Site) :
    entries (cutoff D C) = r.map (fun l ↦ (placed L D l).map Prod.snd) := by
  rw [entries_cutoff hv, he, instantiate, List.map_map]
  rfl

theorem cutoff_agree {c : Cell} {r : Rule c} {L M N a k : ℕ} {C C' : Circuit}
    (hv : ValidCircuit c.net (torus L) L N C) (he : raw C = instantiate L r)
    (hv' : ValidCircuit c.net (torus M) M N C') (he' : raw C' = instantiate M r)
    (ha : FitsBox r a) (hL : Room c.q a k L) (hM : Room c.q a k M) :
    value (cutoff (box k) C) = value (cutoff (box k) C') := by
  apply Subtype.ext
  rw [entries_value, entries_value, cutoff_entries hv he, cutoff_entries hv' he',
    List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro l hl
  have hp := (placed_perm hL (ha l hl)).trans (placed_perm hM (ha l hl)).symm
  apply (hp.map Prod.snd).prod_eq'
  apply entries_commute c.separated (cutoff_valid hv (box k))
  rw [cutoff_entries hv he]
  exact List.mem_map.mpr ⟨l, hl, rfl⟩

theorem box_lightCone {C : Circuit} {L r k : ℕ} (h : C.length ≤ r)
    (hL : 2*(k + r*r) < L) :
    LightCone L r (torus L) (box (k + r*r)) C.length (fun i ↦ box (k + i*r)) := by
  refine ⟨fun i hi ↦ box_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hi.trans h)) _), ?_⟩
  intro i hi
  simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  have hc : k + i*r + r ≤ k + r*r := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_trans hi h)) _
  exact ⟨box_mono (Nat.le_add_right _ _), fun x hx y hy hxy ↦
    near_box hx hy hxy (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hL)⟩

theorem box_action {c : Cell} {C : Circuit} {L r k : ℕ}
    (h : ValidCircuit c.net (torus L) L r C) (hL : 2*(k + r*r) < L)
    {X : Op} (hX : X ∈ localAlg ((box k).sup c.net)) :
    conjugate (value C) X ∈ localAlg ((box (k+r*r)).sup c.net) ∧
      conjugate (value C) X = conjugate (value (cutoff (box (k+r*r)) C)) X := by
  have hx : X ∈ localAlg ((box (k + 0*r)).sup c.net) := by simpa using hX
  have hc := circuit_lightCone c.separated h.2 (box_lightCone h.1 hL) hx
  exact ⟨localAlg_mono (Finset.sup_mono (box_mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.1) _))) hc.1, hc.2⟩

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {F : Family G}

/-- Uniformity on all operators of a given patch, including odd operators. -/
theorem Admissible.patch (h : Admissible e F) (g : G) (k : ℕ) :
    ∃ N m, ∀ L, Compatible F.cell.q N L →
      ∀ X ∈ localAlg ((box k).sup F.cell.net),
        conjugate (F.op L g) X ∈ localAlg ((box m).sup F.cell.net) ∧
          PlaneValue F g X (conjugate (F.op L g) X) := by
  obtain ⟨n, r, hv⟩ := h
  obtain ⟨a, ha⟩ := fitsBox_exists (F.rule g)
  let m := k+r*r
  obtain ⟨u, hu⟩ := space_for F.cell.q a m F.cell.positive
  let N := max (max n u) (2*m+1)
  have lower (L) (hL : Compatible F.cell.q N L) :
      Compatible F.cell.q n L ∧ Room F.cell.q a m L ∧ 2*m < L := by
    obtain ⟨h1, h2⟩ := max_le_iff.mp hL.2.1
    obtain ⟨hn, ht⟩ := max_le_iff.mp h1
    exact ⟨⟨hL.1, hn, hL.2.2⟩, hu L ⟨hL.1, ht, hL.2.2⟩, h2⟩
  refine ⟨N, m, ?_⟩
  intro L hL X hX
  obtain ⟨hl, hr, hlen⟩ := lower L hL
  obtain ⟨he, hc⟩ := (hv L hl).1 g
  have hx := box_action hc hlen hX
  refine ⟨hx.1, N, fun M hM ↦ ?_⟩
  obtain ⟨hm, hr', hmen⟩ := lower M hM
  obtain ⟨he', hc'⟩ := (hv M hm).1 g
  exact (box_action hc' hmen hX).2.trans
    ((congrArg (fun u ↦ conjugate u X) (cutoff_agree hc' he' hc he ha hr' hr)).trans hx.2.symm)

end Onsiteability
