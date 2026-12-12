import Onsiteability.CircuitMove

/-!
# One translation of the physical, carrier and regular registers

A single slot permutation gives all three maps at once. These are
ambient coordinate changes, not gates of the final circuit.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

def regularDevice (B : Type) : Device := ⟨1,Nat.card B - 1⟩

variable {N n D : ℕ} {c : Cell} {B : Type} {i : Grid N} {x : Site}
  {A : Finset Site} {w : U}

def FullShift (c : Cell) (D : ℕ) (B : Type) (n : ℕ) (i : Grid N) (w : U) : Prop :=
  Transports c (Carrier.device D) (2*n*N) (shift (2*n) (gridPoint i)) w ∧
  ∀ x ∈ torus (2*n*N), Moves w (regularDevice B) 2 x (placeAt n i x)

theorem full_shift (pn : 0 < n) (p : 0 < N) (c : Cell) (D : ℕ) (B : Type) (i : Grid N) :
    ∃ w, FullShift c D B n i w := by
  let L := 2*n*N
  let K := (torus L).biUnion fun x ↦
    slots (c.device x) 0 ∪ slots (Carrier.device D) 1 ∪ slots (regularDevice B) 2
  obtain ⟨u,l,h⟩ := per_slot K (perm (by unfold L; positivity : 0 < L) (shift (2*n) (gridPoint i)))
  refine ⟨u,⟨l.2,fun x hx ↦ ⟨fun a ha ↦ ?_,fun a ha ↦ ?_⟩⟩,fun x hx a ha ↦ ?_⟩
  · exact h a (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_union_left _
      (Finset.mem_union_left _ ha)⟩) ⟨x,hx⟩
  · exact h a (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_union_left _
      (Finset.mem_union_right _ ha)⟩) ⟨x,hx⟩
  · exact h a (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_union_right _ ha⟩) ⟨x,hx⟩

theorem place_inj (i : Grid N) (h : A ⊆ torus (2*n*N)) : Set.InjOn (placeAt n i) A :=
  fun _ hx _ hy ↦ Relabel.injective _ (h hx) (h hy)

theorem place_device (q : c.q ∣ 2*n) (i : Grid N) (x : Site) :
    c.device (placeAt n i x) = c.device x := by
  have z : shift (2*n) (gridPoint i) = shift c.q (shift (2*n/c.q) (gridPoint i)) := by
    rw [← shift_mul,Nat.mul_div_cancel' q]
  rw [placeAt,z,cell_at (dvd_mul_of_dvd_left q _)]

namespace FullShift
variable (h : FullShift c D B n i w)
include h

theorem old (q : c.q ∣ 2*n) (hx : x ∈ torus (2*n*N)) :
    Reindexes w (enlarged c D x) (enlarged c D (placeAt n i x)) := by
  refine Reindexes.sup ?_ ((h.1.2 x hx).2.reindexes h.1.1)
    (Device.disjoint _ _ (Or.inr (by decide))) (Device.disjoint _ _ (Or.inr (by decide)))
  rw [Cell.net,Cell.net,place_device q]
  exact (h.1.2 x hx).1.reindexes h.1.1

theorem regular (hx : x ∈ torus (2*n*N)) :
    Reindexes w (RegularNet.slot B 2 x) (RegularNet.slot B 2 (placeAt n i x)) := by
  rw [RegularNet.asDevice,RegularNet.asDevice]
  exact (h.2 x hx).reindexes h.1.1

theorem site (q : c.q ∣ 2*n) (hx : x ∈ torus (2*n*N)) :
    Reindexes w (balanced c D B x) (balanced c D B (placeAt n i x)) :=
  (h.old q hx).sup (h.regular hx) (balanced_fresh ..) (balanced_fresh ..)

theorem patch (q : c.q ∣ 2*n) (sub : A ⊆ torus (2*n*N)) :
    Reindexes w (A.sup (balanced c D B)) ((A.image (placeAt n i)).sup (balanced c D B)) :=
  Reindexes.aggregate (fun _ hx ↦ h.site q (sub hx)) h.1.1
    (balanced_geo _ _ _).separated (balanced_geo _ _ _).separated (place_inj i sub)

theorem circuit (q : c.q ∣ 2*n) (sub : A ⊆ torus (2*n*N)) {r : ℕ} {C : Circuit}
    (v : ValidCircuit (balanced c D B) A 0 r C) :
    ValidCircuit (balanced c D B) (A.image (placeAt n i)) (2*n*N) r
      (moveCircuit (placeAt n i) w C) :=
  v.relocate (place_inj i sub) (fun _ hx ↦ h.site q (sub hx)) h.1.1
    (balanced_geo _ _ _).separated (balanced_geo _ _ _).separated fun _ _ y ↦ y.moved _ _

end FullShift
end Onsiteability.Face
