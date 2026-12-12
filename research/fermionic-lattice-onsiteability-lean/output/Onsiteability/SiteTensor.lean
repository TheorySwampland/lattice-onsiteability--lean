import Onsiteability.PatchProduct
import Onsiteability.ReferenceTensor

/-! # A sitewise tensor of exact products and their fixed even rays -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

def Based (e : Extension G B) (A : Finset Site) (n : Site → Region)
    (v : Site → G →* U) : Prop :=
  ∀ i ∈ A, Onsite e (n i) (v i) ∧ Reference e (n i) (v i)

theorem Based.pair {A : Finset Site} {n t : Site → Region} {v w : Site → G →* U}
    (h : Based e A n v) (k : Based e A t w) (p : Geometric (n ⊔ t))
    (d : ∀ i, Disjoint (n i) (t i)) :
    ∃ u, Based e A (n ⊔ t) u ∧ ∀ g, onsiteProduct A.toList u g =
      onsiteProduct A.toList v g * onsiteProduct A.toList w g := by
  have a (i) (hi : i ∈ A) :
      ∃ u, (Onsite e ((n ⊔ t) i) u ∧ Reference e ((n ⊔ t) i) u) ∧
        ∀ g, u g = v i g * w i g := by
    obtain ⟨c,b⟩ := h i hi
    obtain ⟨s,r⟩ := k i hi
    exact ⟨_,⟨onsite_pair c s (d i),Reference.tensor c s (d i) b r _⟩,fun _ ↦ rfl⟩
  choose! u g y using a
  refine ⟨u,g,fun l ↦ ?_⟩
  have z := Parallel.mul (C := A) (fun i _ j _ ↦ p.separated i j)
    (fun i hi ↦ ((h i hi).1.1 l).mono le_sup_left) (fun i hi ↦ ((k i hi).1.1 l).mono le_sup_right)
  refine Eq.trans ?_ z
  exact congrArg List.prod (List.map_congr_left fun i hi ↦ y i (Finset.mem_toList.mp hi) l)

namespace Face
open Tangent

def spare (D : ℕ) (B : Type) := Carrier.net D ⊔ RegularNet.slot B 2 ⊔ register B

theorem spare_geo (D : ℕ) (B : Type) : Geometric (spare D B) :=
  ((Carrier.geometric D).join (RegularNet.geometric B 2)).join (register_geo B)

theorem recorded_eq (c : Cell) (D : ℕ) (B : Type) :
    recorded c D B = c.net ⊔ spare D B := by
  simp only [recorded,balanced,enlarged,spare,sup_assoc]

theorem spare_fresh (c : Cell) (D : ℕ) (B : Type) (x y : Site) :
    Disjoint (c.net x) (spare D B y) := by
  rw [spare,Pi.sup_apply,Pi.sup_apply,RegularNet.asDevice,register_device,
    disjoint_sup_right,disjoint_sup_right]
  exact ⟨⟨Device.disjoint _ _ (Or.inr (by decide)),Device.disjoint _ _ (Or.inr (by decide))⟩,
    Device.disjoint _ _ (Or.inr (by decide))⟩

end Face
end Onsiteability
