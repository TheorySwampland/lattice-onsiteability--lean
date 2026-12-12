import Onsiteability.ExactDisk
import Onsiteability.BlockCut
import Onsiteability.Patch

/-!
# Necessity in the periodic Atlas convention

Original proof, necessity-route.md. Choose a torus for each disk large enough
to represent every group element on the whole core simultaneously. Cut at whole
blocks and remove the deep onsite auxiliary factors before using the disk lemma.
Only the remaining collar factors occur in the four tests.
-/

/-!
## Removing a spectator onsite action exactly

A disk representation on R and T whose conjugation on T is an honest onsite
factor can be divided by that factor. The result is an honest representation
supported on R. The exterior test uses *all* the external generators.
No inverse-index symmetry is adjoined.
-/

noncomputable section
namespace Onsiteability

theorem supported_remove {R T : Region} {u : U} (h : LocalEven (R ⊔ T) u)
    (ht : ∀ X ∈ localAlg T, conjugate u X = X) : Supported R u := by
  refine ⟨⟨_, h⟩, fun S hs X hX ↦ ?_⟩
  let E := StarAlgHom.equalizer (conjugate u).toStarAlgHom (StarAlgHom.id ℂ Op)
  have hh : localAlg S ≤ E := by
    apply StarAlgebra.adjoin_le
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, a, b, rfl⟩)
    · change conjugate u (create x) = create x
      by_cases he : x ∈ T.1
      · exact ht _ (create_mem he)
      · have ho : x ∉ R.1 := Finset.disjoint_right.mp hs.1 hx
        have hf : Separate (R ⊔ T) ({x}, ∅) := by simp [Separate, he, ho]
        exact h.fixes hf (create_mem (by simp))
    · change conjugate u (spin x a b) = spin x a b
      by_cases he : x ∈ T.2
      · exact ht _ (spin_mem he a b)
      · have ho : x ∉ R.2 := Finset.disjoint_right.mp hs.2 hx
        have hf : Separate (R ⊔ T) (∅, {x}) := by simp [Separate, he, ho]
        exact h.fixes hf (spin_mem (by simp) a b)
  exact hh hX

theorem commute_of_fixed {u v : U} (h : conjugate u v.val = v.val) : Commute u v := by
  apply Subtype.ext
  change u.val * v.val = v.val * u.val
  rw [conjugate_apply] at h
  conv_rhs => lhs; rw [← h]
  rw [mul_assoc _ (star _), u.property.1, mul_one]

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

theorem cancel_onsite {R T : Region} (hd : Disjoint R T) {V Z : G →* U}
    (hv : Onsite e (R ⊔ T) V) (hz : Onsite e T Z)
    (ha : ∀ g X, X ∈ localAlg T → conjugate (V g) X = conjugate (Z g) X) :
    ∃ Y : G →* U, Y (parity e) = regionParity R ∧
      ∀ g, Supported R (Y g) ∧
        ∀ X ∈ localAlg R, conjugate (Y g) X = conjugate (V g) X := by
  let f := fun g ↦ (Z g)⁻¹ * V g
  have hfix (g : G) (X : Op) (hx : X ∈ localAlg T) : conjugate (f g) X = X := by
    dsimp only [f]
    rw [conjugate_mul, ha g X hx, ← conjugate_mul, inv_mul_cancel, conjugate_one]
  have hcomm (g k) : Commute (f g) (Z k) := commute_of_fixed (hfix g _ (hz.1 k).1)
  have he (g) : V g = Z g * f g := by simp [f]
  have hmul (g k) : f (g*k) = f g * f k := by
    apply mul_left_cancel (a := Z (g*k))
    rw [← he, map_mul, map_mul, he g, he k, mul_assoc, ← mul_assoc (f g),
      (hcomm g k).eq]
    simp only [mul_assoc]
  let Y : G →* U := ⟨⟨f, by simp [f]⟩, hmul⟩
  have hy (g) : Y g = V g * (Z g)⁻¹ := by
    change f g = _
    rw [he g, ← (hcomm g g).eq, mul_inv_cancel_right]
  refine ⟨Y, ?_, fun g ↦ ⟨?_, ?_⟩⟩
  · rw [hy, hv.2, hz.2, regionParity_sup hd, mul_inv_cancel_right]
  · have hloc : LocalEven (R ⊔ T) (Y g) :=
      ((hz.1 g).inv.mono le_sup_right).mul (hv.1 g)
    exact supported_remove hloc (hfix g)
  · intro X hx
    rw [hy, conjugate_mul, (hz.1 g).inv.fixes (Prod.disjoint_iff.mp hd.symm) hx]

end Onsiteability
end

/-!
## Which extra factors survive a disk cut?

Only the finite ancillary factors anchored in the active collar survive.
The exact bulk representation to divide out is the restriction of the supplied
ancillary product to the anchors in the core.
-/

noncomputable section
namespace Onsiteability
namespace Blocking

variable {L r : ℕ} (b : Blocking L) (c : Cell) (D : Disk)

theorem net_geometric : Geometric (b.net c) := by
  intro x
  apply Located.sup (c.geometric x)
  split
  · exact (b.extra x).located x 1
  · exact located_bot _

theorem phys_aux (x y : Site) : Disjoint (c.net x) (b.auxiliary y) :=
  Device.disjoint _ _ (Or.inr (by decide))

theorem auxiliary_separated : Separated b.auxiliary :=
  fun _ _ h ↦ Device.disjoint _ _ (Or.inl h)

theorem le_net (x : Site) : c.net x ≤ b.net c x := le_sup_left

theorem aux_le_net {x : Site} (hx : x ∈ b.anchor) : b.auxiliary x ≤ b.net c x := by
  rw [net, ite_eq_left hx]
  exact le_sup_right

theorem block_net {x : Site} (hx : x ∈ b.anchor) :
    (b.block x).sup (b.net c) = b.enlarged c x := by
  apply le_antisymm
  · refine Finset.sup_le fun y hy ↦ sup_le (le_sup_of_le_left (Finset.le_sup hy)) ?_
    split
    next h =>
      have he : x = y := by
        by_contra hne
        exact Finset.disjoint_left.mp (b.separate _ hx _ h hne) hy (b.rooted _ h)
      subst y
      exact le_sup_right
    next => exact bot_le
  · refine sup_le (Finset.sup_mono_fun (fun i _ ↦ b.le_net c i)) ?_
    exact Finset.le_sup_of_le (b.rooted _ hx) (b.aux_le_net c hx)

/-- The actual disk and only its allowed collar pads, specified by their original anchors. -/
def cut (b : Blocking L) (D : Disk) : Cut :=
  ⟨b.inside D, fun x ↦ if x ∈ b.anchor then some (b.extra x) else none⟩

/-- Original onsite factors in the deep interior. -/
def bulk (b : Blocking L) (D : Disk) (r : ℕ) : Finset Site := b.anchor ∩ D.core r

/-- Region of registers to be removed. -/
def bulkReg (b : Blocking L) (D : Disk) (r : ℕ) : Region :=
  (b.bulk D r).sup b.auxiliary

/-- Remaining active region. -/
def active (b : Blocking L) (c : Cell) (D : Disk) (r : ℕ) : Region :=
  (b.inside D).sup ((b.cut D).net D r c)

theorem cut_net_le (x : Site) : (b.cut D).net D r c x ≤ b.net c x := by
  refine sup_le (b.le_net c x) ?_
  by_cases ha : x ∈ b.anchor
  · by_cases hb : x ∈ (b.cut D).belt D r
    · rw [ite_eq_left hb]
      simpa [cut, ha, auxiliary] using b.aux_le_net c ha
    · simp [hb]
  · split <;> simp [cut, ha]

theorem core_le_active (r : ℕ) (hcore : D.core r ⊆ b.inside D) :
    (D.core r).sup c.net ≤ b.active c D r := by
  exact Finset.sup_le fun x hx ↦ Finset.le_sup_of_le (hcore hx) le_sup_left

theorem bulk_le_core (r : ℕ) : b.bulkReg D r ≤ (D.core r).sup (b.net c) := by
  refine Finset.sup_le fun x hx ↦ ?_
  obtain ⟨ha, hd⟩ := Finset.mem_inter.mp hx
  exact Finset.le_sup_of_le hd (b.aux_le_net c ha)

theorem core_le_enlarged (r : ℕ) :
    (D.core r).sup c.net ≤ (D.core r).sup (b.net c) :=
  Finset.sup_mono_fun fun x _ ↦ b.le_net c x

theorem bulk_disjoint (r : ℕ) : Disjoint (b.active c D r) (b.bulkReg D r) := by
  refine Finset.disjoint_sup_left.mpr fun x _ ↦
    Finset.disjoint_sup_right.mpr fun y hy ↦ ?_
  obtain ⟨_, hy⟩ := Finset.mem_inter.mp hy
  rw [Cut.net, disjoint_sup_left]
  refine ⟨b.phys_aux c x y, ?_⟩
  split
  next h =>
    have hx := (Finset.mem_inter.mp h).2
    have hne : x ≠ y := fun he ↦ Finset.disjoint_left.mp (D.collar_disjoint r) (he.symm ▸ hy) hx
    by_cases ha : x ∈ b.anchor
    · simpa [cut, ha, auxiliary] using b.auxiliary_separated x y hne
    · simp [cut, ha]
  next => exact disjoint_bot_left

theorem region_split (r : ℕ) (hc : D.core r ⊆ b.inside D) :
    (b.inside D).sup (b.net c) = b.active c D r ⊔ b.bulkReg D r := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx ↦ ?_
    have hx' : (b.cut D).net D r c x ≤ b.active c D r := Finset.le_sup hx
    refine sup_le (le_sup_of_le_left (le_trans le_sup_left hx')) ?_
    split
    next ha =>
      by_cases hi : x ∈ D.core r
      · exact le_sup_of_le_right (Finset.le_sup (Finset.mem_inter.mpr ⟨ha, hi⟩))
      · have ho : x ∈ D.outer r := D.mono (by simp) (b.inside_subset D hx)
        have hb : x ∈ (b.cut D).belt D r :=
          Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨ho,hi⟩⟩
        rw [Cut.net, ite_eq_left hb] at hx'
        have hh := le_trans le_sup_right hx'
        exact le_sup_of_le_left (by simpa [cut, ha, auxiliary] using hh)
    next => exact bot_le
  · refine sup_le (Finset.sup_mono_fun fun x _ ↦ b.cut_net_le c D x) ?_
    exact (b.bulk_le_core c D r).trans (Finset.sup_mono hc)

theorem physical_disjoint (S T : Finset Site) :
    Disjoint (S.sup c.net) (T.sup b.auxiliary) :=
  Finset.disjoint_sup_left.mpr fun x _ ↦
    Finset.disjoint_sup_right.mpr fun y _ ↦ b.phys_aux c x y

theorem cut_valid {r : ℕ} (hb : b.Bounded r)
    (hc : D.core (margin (2*r+1)) ⊆ b.inside D) :
    (b.cut D).Valid D (margin (2*r+1)) := by
  refine ⟨hc, (b.inside_subset D).trans (D.mono (by simp)), ?_⟩
  intro x _ d hd
  by_cases ha : x ∈ b.anchor
  · simp [cut, ha] at hd
    subst d
    exact (hb x ha).2.trans (by unfold margin; omega)
  · simp [cut, ha] at hd

end Blocking
end Onsiteability
end

/-!
## Restricting the ancillary product to the interior

Products are rearranged using disjointness and evenness. The input representation
acts identically on ancillary factors and vice versa, also for odd observables.
-/

noncomputable section
namespace Onsiteability

private theorem ordered_split {ι : Type} [DecidableEq ι] {S T : Finset ι} (ht : T ⊆ S)
    (f : ι → U) (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Commute (f x) (f y)) :
    (S.toList.map f).prod = (T.toList.map f).prod * ((S \ T).toList.map f).prod := by
  have hn : (T.toList ++ (S \ T).toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have hp : S.toList.Perm (T.toList ++ (S \ T).toList) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn).mpr
    intro x
    simp only [Finset.mem_toList, List.mem_append, Finset.mem_sdiff]
    exact ⟨fun hx ↦ or_iff_not_imp_left.2 fun hn ↦ ⟨hx, hn⟩, fun h ↦ h.elim (fun hx ↦ ht hx) And.left⟩
  have hc : (S.toList.map f).Pairwise Commute :=
    List.pairwise_map.mpr ((List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList S)).imp_of_mem
      fun {x y} hx hy ↦ hf x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy))
  rw [(hp.map f).prod_eq' hc, List.map_append, List.prod_append]

namespace Blocking

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {L : ℕ} (b : Blocking L) {v : Site → G →* U}

theorem product_local (h : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x)) (g : G) :
    LocalEven (b.anchor.sup b.auxiliary) (b.product v g) := by
  refine local_product fun u hu ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  exact ((h _ (Finset.mem_toList.mp hx)).1 g).mono (Finset.le_sup (Finset.mem_toList.mp hx))

theorem product_on_physical {c : Cell} {S : Finset Site} {X : Op}
    (h : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x)) (g : G)
    (hx : X ∈ localAlg (S.sup c.net)) : conjugate (b.product v g) X = X :=
  (b.product_local h g).fixes (Prod.disjoint_iff.mp (b.physical_disjoint c _ _).symm) hx

/-- On any selected subset of the ancillary registers, the complete ancillary
action has the same conjugation action as their honest subproduct. -/
theorem ancillary_restriction (h : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    {T : Finset Site} (ht : T ⊆ b.anchor) :
    ∃ Z : G →* U, Onsite e (T.sup b.auxiliary) Z ∧ ∀ g X, X ∈ localAlg (T.sup b.auxiliary) →
      conjugate (b.product v g) X = conjugate (Z g) X := by
  obtain ⟨Z, hz, hval⟩ := assemble_finset
    (R := b.auxiliary) (S := T) (u := v)
    (fun x _ y _ hxy ↦ b.auxiliary_separated x y hxy) (fun x hx ↦ h x (ht hx))
  refine ⟨Z, hz, fun g X hx ↦ ?_⟩
  let f := fun x ↦ v x g
  have hs : b.product v g = Z g * (((b.anchor \ T).toList.map f).prod) := by
    rw [hval]
    exact ordered_split ht f fun x hy y hz hxy ↦
      ((h _ hy).1 g).commute ((h _ hz).1 g) (Prod.disjoint_iff.mp (b.auxiliary_separated x y hxy))
  have hc : LocalEven ((b.anchor \ T).sup b.auxiliary)
      (((b.anchor \ T).toList.map f).prod) := by
    apply local_product
    intro u hu
    obtain ⟨x, hy, rfl⟩ := List.mem_map.mp hu
    have hh := Finset.mem_toList.mp hy
    exact ((h _ (Finset.mem_sdiff.mp hh).1).1 g).mono (Finset.le_sup hh)
  have hd : Disjoint (b.anchor \ T) T :=
    Finset.disjoint_left.mpr fun _ hy hh ↦ (Finset.mem_sdiff.mp hy).2 hh
  rw [hs, conjugate_mul, hc.fixes (b.auxiliary_separated.on_sets hd) hx]

/-- The physical symmetry cancels from the interior ancillary test. -/
theorem ancillary_cancel {c : Cell} {T : Finset Site}
    (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x)) (g : G) {u : U}
    (hu : LocalEven ((torus L).sup c.net) u) {X : Op}
    (hx : X ∈ localAlg (T.sup b.auxiliary)) :
    conjugate (u * b.product v g) X = conjugate (b.product v g) X := by
  have hcomm := hu.commute (b.product_local hv g) (Prod.disjoint_iff.mp (b.physical_disjoint c _ _))
  rw [hcomm.eq, conjugate_mul, hu.fixes (Prod.disjoint_iff.mp (b.physical_disjoint c _ _)) hx]

end Blocking
end Onsiteability
end

/-!
## Necessity in the periodic Atlas convention

For each disk choose a torus that is already exact on the entire core for all
group elements. This removes the subsequence/compactness step of the manuscript.
Cut the conjugating circuit at whole blocks, then divide out only the genuine
onsite representation of the deep ancillary factors. The resulting operator
fixes their whole graded algebra. The remaining pads are confined to the collar.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {F : Family G}

/-- Choose one compatible torus for all elements and for all operators on a fixed core.
Neither the partition nor the conjugator needs to be periodic in the volume. -/
theorem Admissible.choose_volume [Finite G] (h : Admissible e F)
    (D : Disk) (w N : ℕ) {q : ℕ} (hq : 0 < q) (hd : F.cell.q ∣ q) :
    ∃ L, Compatible q N L ∧ FitsDisk D L w ∧
      (∀ g, LocalEven ((torus L).sup F.cell.net) (F.op L g)) ∧
      ∀ g X, X ∈ localAlg ((D.core (margin w)).sup F.cell.net) →
        PlaneValue F g X (conjugate (F.op L g) X) := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨k, hk⟩ := within_box (D.core (margin w))
  choose t m ht using fun g ↦ h.patch g k
  obtain ⟨n, hn⟩ := FitsDisk.large D w
  obtain ⟨a, _, ha⟩ := h
  obtain ⟨L, hL, hs, hqL⟩ := compatible_large hq
    (max (max N n) (max a (Finset.univ.sup t)))
  obtain ⟨h1,h2⟩ := max_le_iff.mp hs
  obtain ⟨hN, hfit⟩ := max_le_iff.mp h1
  obtain ⟨hvol, hall⟩ := max_le_iff.mp h2
  have hdiv := dvd_trans hd hqL
  refine ⟨L, ⟨hL, hN, hqL⟩, hn L hfit, fun g ↦ ((ha L ⟨hL, hvol, hdiv⟩).1 g).2.local_value,
    fun g X hx ↦ ?_⟩
  have htg : t g ≤ L := (Finset.le_sup (f := t) (Finset.mem_univ g)).trans hall
  exact (ht g L ⟨hL, htg, hdiv⟩ X (localAlg_mono (Finset.sup_mono hk) hx)).2

/-- Transferring a propagation bound to the active registers after exact cancellation. -/
theorem spreads_after_cancellation {A : Finset Site} {w : ℕ} {n m : Site → Region}
    (hle : ∀ x, n x ≤ m x) {u v : U} (hv : Spreads m A w v)
    (he : ∀ X ∈ localAlg (A.sup n), conjugate u X = conjugate v X) : Spreads n A w u := by
  intro x hx X hX
  rw [he _ (localAlg_mono (Finset.le_sup hx) hX)]
  exact hv.restrict hle _ hx _ hX

/-- A single finite-volume conjugacy gives the required *original-system* disk
restriction whenever the volume is large enough for that disk. -/
theorem OnsiteAt.exact_disk {L r : ℕ} (D : Disk) (h : OnsiteAt e F r L)
    (hd : FitsDisk D L (2*r+1))
    (hF : ∀ g, LocalEven ((torus L).sup F.cell.net) (F.op L g))
    (hplane : ∀ g X, X ∈ localAlg ((D.core (margin (2*r+1))).sup F.cell.net) →
      PlaneValue F g X (conjugate (F.op L g) X)) :
    ∃ (d : Cut) (V : G →* U), d.Valid D (margin (2*r+1)) ∧
      V (parity e) = d.P D (margin (2*r+1)) F.cell ∧
      ∀ g, DiskQCA (d.net D (margin (2*r+1)) F.cell) d.inside (margin (2*r+1)) (V g) ∧
        ∀ X ∈ localAlg ((D.core (margin (2*r+1))).sup F.cell.net),
          PlaneValue F g X (conjugate (V g) X) := by
  obtain ⟨b, v, u, W, hb, hu, hw, hconj⟩ := h
  let w := 2*r+1
  let R := margin w
  let net := b.net F.cell
  let A := b.inside D
  let d := b.cut D
  have hn : Geometric net := b.net_geometric F.cell
  have hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) := fun x hx ↦ (hu x hx).1
  have ht : ∀ x ∈ b.anchor, Onsite e ((b.block x).sup net) (u x) := by
    intro x hx
    dsimp only [net]
    rw [b.block_net F.cell hx]
    exact (hu _ hx).2.2
  have hsmall : b.SmallBlocks r := fun x hx ↦ (hb x hx).1
  have hsw : b.SmallBlocks w := by
    intro x hx a ha y hy
    obtain ⟨z, h1, h2⟩ := hsmall x hx a ha y hy
    exact ⟨z, h1.trans (by unfold w; omega), h2.trans (by unfold w; omega)⟩
  have hinner : D.sites (-(2*w : ℝ)) ⊆ A := b.inside_contains hd hsw
  have hc : D.core R ⊆ A := by
    apply Finset.Subset.trans _ hinner
    apply D.mono
    have hle : 2*w ≤ R := by unfold R margin; omega
    have hle' : 2*(w : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
    linarith
  let C := fun g ↦ dressed W (b.layer u g)
  have cv (g : G) : ValidCircuit net (torus L) L w (C g) :=
    dressed_valid hw (b.layer_valid hsmall ht g)
  have ce (g : G) : value (C g) = F.op L g * b.product v g := by
    rw [show C g = dressed W (b.layer u g) from rfl, dressed_value, b.layer_value, ← hconj]
    simp [mul_assoc]
  obtain ⟨V, hp, he⟩ := b.dressed_rep D hn.separated ht hw
  have cd (g : G) : ValidCircuit net A 0 R (cutoff A (C g)) :=
    cutoff_plane_valid hd (b.inside_subset D) (cv g)
  have vo : Onsite e (A.sup net) V := by
    refine ⟨fun g ↦ ?_, hp⟩
    rw [he]
    exact (cd g).local_value
  have vi (g : G) (X : Op) (hx : X ∈ localAlg ((D.core R).sup net)) :
      conjugate (V g) X = conjugate (F.op L g * b.product v g) X := by
    rw [he, ← ce]
    exact (cutoff_on_disk hn.separated hd hinner (cv g) hx).symm
  obtain ⟨Z, hz, hzact⟩ := b.ancillary_restriction hv
    (show b.bulk D R ⊆ b.anchor from Finset.inter_subset_left)
  have hmatch (g : G) (X : Op) (hx : X ∈ localAlg (b.bulkReg D R)) :
      conjugate (V g) X = conjugate (Z g) X := by
    rw [vi g _ (localAlg_mono (b.bulk_le_core F.cell D R) hx),
      b.ancillary_cancel hv g (hF g) hx, hzact g X hx]
  have hsplit : A.sup net = b.active F.cell D R ⊔ b.bulkReg D R :=
    b.region_split F.cell D R hc
  rw [hsplit] at vo
  obtain ⟨Y, hyp, hy⟩ := cancel_onsite (b.bulk_disjoint F.cell D R) vo hz hmatch
  have hprop (g : G) : Spreads (d.net D R F.cell) A (R*R) (Y g) := by
    refine spreads_after_cancellation (v := V g) (b.cut_net_le (r := R) F.cell D) ?_ (hy g).2
    rw [he]
    exact circuit_spread hn (cd g)
  refine ⟨d, Y, b.cut_valid D hb hc, hyp, fun g ↦ ⟨?_, ?_⟩⟩
  · exact ⟨(hy g).1, hprop g, (map_inv Y g) ▸ hprop g⁻¹⟩
  · intro X hx
    rw [(hy g).2 _ (localAlg_mono (b.core_le_active F.cell D R hc) hx),
      vi g _ (localAlg_mono (b.core_le_enlarged F.cell D R) hx), conjugate_mul,
      b.product_on_physical hv g hx]
    exact hplane g X hx

theorem exact_disks_of_stablyOnsite [Finite G] (h : Admissible e F)
    (hs : StablyOnsite e F) : HasExactDisks e F := by
  obtain ⟨q, N, r, hq, hd, hvol⟩ := hs
  refine ⟨margin (2*r+1), by unfold margin; omega, fun D _ ↦ ?_⟩
  obtain ⟨L, hl, hfit, he, hp⟩ := h.choose_volume D (2*r+1) N hq hd
  exact OnsiteAt.exact_disk D (hvol L hl) hfit he hp

/-- The necessity implication of the full periodic statement. -/
theorem necessity : Necessity :=
  fun _ _ _ _ _ _ _ _ s F h hs ↦ vanishing_of_exact_disks s F (exact_disks_of_stablyOnsite h hs)

end Onsiteability
end
