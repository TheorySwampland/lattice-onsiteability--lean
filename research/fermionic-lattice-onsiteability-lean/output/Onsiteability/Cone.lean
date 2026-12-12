import Onsiteability.Circuit
import Onsiteability.Locality
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Exact truncation on a circuit light cone

A disjoint even layer can be restricted to all gates meeting the current support.
The proof applies to an arbitrary operator on that support, including an odd one.
There is no volume-dependent depth in this argument.
-/

noncomputable section
namespace Onsiteability

/-- Different lattice sites use disjoint physical addresses. -/
def Separated (net : Site → Region) : Prop := ∀ x y, x ≠ y → Disjoint (net x) (net y)

theorem Device.disjoint {x y : Site} {i j : ℕ} (a b : Device)
    (h : x ≠ y ∨ i ≠ j) : Disjoint (a.region x i) (b.region y j) := by
  rw [Prod.disjoint_iff]
  constructor
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨m, _, he⟩ := Finset.mem_image.mp hq
    cases he
    simp at h
  · simp [Device.region]
    grind

theorem Cell.separated (c : Cell) : Separated c.net :=
  fun _ _ h ↦ Device.disjoint _ _ (Or.inl h)

theorem Separated.on_sets {net : Site → Region} (h : Separated net)
    {S T : Finset Site} (hd : Disjoint S T) : Separate (S.sup net) (T.sup net) := by
  apply Prod.disjoint_iff.mp
  refine Finset.disjoint_sup_left.mpr fun x hx ↦
    Finset.disjoint_sup_right.mpr fun y hy ↦ h x y ?_
  exact fun he ↦ Finset.disjoint_left.mp hd hx (he.symm ▸ hy)

theorem conjugate_one (X : Op) : conjugate 1 X = X := by rw [map_one]; rfl

theorem conjugate_mul (u v : U) (X : Op) :
    conjugate (u * v) X = conjugate u (conjugate v X) := by rw [map_mul]; rfl

theorem LocalEven.ad_mem {R : Region} {u : U} (hu : LocalEven R u) {X : Op}
    (hX : X ∈ localAlg R) : conjugate u X ∈ localAlg R := by
  rw [conjugate_apply]
  exact mul_mem (mul_mem hu.1 hX) (star_mem hu.1)

theorem local_product {R : Region} {l : List U} (h : ∀ u ∈ l, LocalEven R u) :
    LocalEven R l.prod := by
  induction l with
  | nil => exact LocalEven.one _
  | cons u l ih =>
    exact (h u (List.mem_cons_self ..)).mul (ih fun v hv ↦ h v (List.mem_cons_of_mem u hv))

variable {net : Site → Region} {arena : Set Site} {L r : ℕ}

theorem ValidLayer.local_value {D : Finset Site} {l : Layer}
    (h : ValidLayer net D L r l) : LocalEven (D.sup net) (layerValue l) := by
  apply local_product
  intro u hu
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
  have gv := h.2 g hg
  exact gv.2.2.2.mono (Finset.sup_mono (Finset.coe_subset.mp gv.2.1))

theorem ValidCircuit.local_value {D : Finset Site} {C : Circuit}
    (h : ValidCircuit net D L r C) : LocalEven (D.sup net) (value C) := by
  apply local_product
  intro u hu
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
  exact (h.2 l hl).local_value

theorem Gate.Valid.commute {g k : Gate} (hg : g.Valid net arena L r)
    (hk : k.Valid net arena L r) (hs : Separated net) (hd : Disjoint g.support k.support) :
    Commute g.op k.op :=
  hg.2.2.2.commute hk.2.2.2 (hs.on_sets hd)

theorem ValidLayer.commutes {l : Layer} (hl : ValidLayer net arena L r l)
    (hs : Separated net) : (l.map Gate.op).Pairwise Commute := by
  rw [List.pairwise_map]
  exact hl.1.imp_of_mem fun {_ _} hg hk hd ↦ (hl.2 _ hg).commute (hl.2 _ hk) hs hd

theorem ValidLayer.value_perm {l l' : Layer} (hl : ValidLayer net arena L r l)
    (hs : Separated net) (h : l.Perm l') : layerValue l = layerValue l' :=
  (h.map Gate.op).prod_eq' (hl.commutes hs)

/-- Delete a subset of gates in a layer when all deleted gates miss the input.
Pairwise disjointness, not evenness of the input, justifies moving a deleted gate. -/
theorem layer_restrict (hs : Separated net) {A : Finset Site} {X : Op}
    (hX : X ∈ localAlg (A.sup net)) (keep : Gate → Bool) {l : Layer}
    (hl : ValidLayer net arena L r l)
    (h : ∀ g ∈ l, keep g = false → Disjoint g.support A) :
    conjugate (layerValue l) X = conjugate (layerValue (l.filter keep)) X := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have hg := hl.2 g (List.mem_cons_self ..)
    have ht : ValidLayer net arena L r l :=
      ⟨(List.pairwise_cons.mp hl.1).2, fun k hk ↦ hl.2 _ (List.mem_cons_of_mem _ hk)⟩
    have he := ih ht (fun k hk ↦ h k (List.mem_cons_of_mem _ hk))
    cases hk : keep g with
    | true =>
      rw [List.filter_cons_of_pos hk]
      change conjugate (g.op * layerValue l) X =
        conjugate (g.op * layerValue (l.filter keep)) X
      rw [conjugate_mul, conjugate_mul, he]
    | false =>
      rw [List.filter_cons_of_neg (p := keep) (a := g) (by simp [hk])]
      have hc : Commute g.op (layerValue l) :=
        Commute.list_prod_right (l.map Gate.op) g.op (List.pairwise_cons.mp (hl.commutes hs)).1
      change conjugate (g.op * layerValue l) X = _
      rw [hc.eq, conjugate_mul, hg.2.2.2.fixes
        (hs.on_sets (h g (List.mem_cons_self ..) hk)) hX, he]

/-- The one-step neighborhood condition relative to an ambient set. -/
def Surrounds (L r : ℕ) (arena : Set Site) (A D : Finset Site) : Prop :=
  ∀ x ∈ A, ∀ y ∈ arena, Near L r x y → y ∈ D

theorem layer_cutoff (hs : Separated net) {A D : Finset Site} {X : Op}
    (hX : X ∈ localAlg (A.sup net)) {l : Layer} (hl : ValidLayer net arena L r l)
    (hd : Surrounds L r arena A D) :
    conjugate (layerValue l) X =
      conjugate (layerValue (l.filter (fun g ↦ decide (g.support ⊆ D)))) X := by
  refine layer_restrict hs hX _ hl fun g hg hno ↦ ?_
  apply Finset.disjoint_left.mpr
  intro x hx ha
  have gv := hl.2 g hg
  have hsub : g.support ⊆ D := fun y hy ↦ hd _ ha _ (gv.2.1 hy) (gv.2.2.1 x hx y hy)
  simp [hsub] at hno

theorem layer_support (hs : Separated net) {A D : Finset Site} {X : Op}
    (hX : X ∈ localAlg (A.sup net)) {l : Layer} (hl : ValidLayer net arena L r l)
    (ha : A ⊆ D) (hd : Surrounds L r arena A D) :
    conjugate (layerValue l) X ∈ localAlg (D.sup net) := by
  rw [layer_cutoff hs hX hl hd]
  have hc : ValidLayer net D L r (l.filter (fun g ↦ decide (g.support ⊆ D))) := by
    refine ⟨hl.1.filter _, ?_⟩
    intro g hg
    obtain ⟨hm, hsub⟩ := List.mem_filter.mp hg
    have he := hl.2 g hm
    have hgD : g.support ⊆ D := of_decide_eq_true hsub
    exact ⟨he.1, Finset.coe_subset.mpr hgD, he.2.2⟩
  exact hc.local_value.ad_mem (localAlg_mono (Finset.sup_mono ha) hX)

/-- A finite support filtration for the successive layers, in application order. -/
def LightCone (L r : ℕ) (arena : Set Site) (D : Finset Site) (k : ℕ)
    (A : ℕ → Finset Site) : Prop :=
  (∀ i, i ≤ k → A i ⊆ D) ∧
  ∀ i, i < k → A i ⊆ A (i+1) ∧ Surrounds L r arena (A i) (A (i+1))

theorem circuit_lightCone (hs : Separated net) {C : Circuit} {A : ℕ → Finset Site}
    {D : Finset Site} {X : Op} (hv : ∀ l ∈ C, ValidLayer net arena L r l)
    (hc : LightCone L r arena D C.length A) (hX : X ∈ localAlg ((A 0).sup net)) :
    conjugate (value C) X ∈ localAlg ((A C.length).sup net) ∧
      conjugate (value C) X = conjugate (value (cutoff D C)) X := by
  induction C with
  | nil => exact ⟨by simpa [value, conjugate_one] using hX, rfl⟩
  | cons l C ih =>
    have hc' : LightCone L r arena D C.length A :=
      ⟨fun i h ↦ hc.1 i (Nat.le_succ_of_le h), fun i h ↦ hc.2 i (Nat.lt_succ_of_lt h)⟩
    obtain ⟨hm, he⟩ := ih (fun k hk ↦ hv k (List.mem_cons_of_mem _ hk)) hc'
    obtain ⟨ha, hd⟩ := hc.2 C.length (Nat.lt_succ_self _)
    have hl := hv l (List.mem_cons_self ..)
    have hsurr : Surrounds L r arena (A C.length) D :=
      fun x hx y hy hn ↦ hc.1 _ le_rfl (hd x hx y hy hn)
    have eq : value (l :: C) = layerValue l * value C := rfl
    rw [eq, conjugate_mul]
    refine ⟨layer_support hs hm hl ha hd, ?_⟩
    have eq' : value (cutoff D (l :: C)) =
        layerValue (l.filter (fun g ↦ decide (g.support ⊆ D))) * value (cutoff D C) := rfl
    rw [eq', conjugate_mul, layer_cutoff hs hm hl hsurr, he]

end Onsiteability
