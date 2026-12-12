import Onsiteability.SingleCut
import Mathlib.RingTheory.Flat.Basic

/-!
# Restricting an internal product to subalgebras

The factors of a smaller product need not generate the entire patch.
The tensor inclusions are injective over the field of complex numbers.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D A B : Algebra} {I J R : Region}

theorem subproduct_injective (ca : C ≤ A) (db : D ≤ B)
    (h : Function.Injective (multiplication A B)) :
    Function.Injective (multiplication C D) := by
  have i : space C ≤ space A := ca
  have j : space D ≤ space B := db
  have e := TensorProduct.map_injective_of_flat_flat (Submodule.inclusion i) (Submodule.inclusion j)
    (Submodule.inclusion_injective i) (Submodule.inclusion_injective j)
  have e' : Function.Injective (Submodule.mulMap (space A) (space B)) := h
  have hi := e'.comp e
  rw [← LinearMap.coe_comp,Submodule.mulMap_comp_map_inclusion i j] at hi
  exact hi

theorem dimension_sup (h : Function.Injective (multiplication C D))
    (hs : space D * space C ≤ space C * space D) :
    Module.finrank ℂ (C ⊔ D : Algebra) = Module.finrank ℂ C * Module.finrank ℂ D := by
  have r : LinearMap.range (multiplication C D) = space (C ⊔ D) :=
    (Submodule.mulMap_range (space C) (space D)).trans (product_eq_sup hs)
  have e := LinearMap.finrank_range_of_inj (f := multiplication C D) h
  rw [r,Module.finrank_tensorProduct] at e
  exact e

theorem dimension_subproduct (h : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs : Supercommute A B) (ca : C ≤ A) (db : D ≤ B) (hc : Graded C) (hd : Graded D) :
    Module.finrank ℂ (C ⊔ D : Algebra) = Module.finrank ℂ C * Module.finrank ℂ D :=
  dimension_sup (subproduct_injective ca db (multiplication_injective h ha hb hs))
    (ordered (db.trans (le_sup_right.trans h.le)) hc hd (hs.mono ca db))

theorem dimension_disjoint (ij : Disjoint I J) (c : C ≤ localAlg I) (d : D ≤ localAlg J)
    (hc : Graded C) (hd : Graded D) :
    Module.finrank ℂ (C ⊔ D : Algebra) = Module.finrank ℂ C * Module.finrank ℂ D :=
  dimension_subproduct (local_sup ..) (graded_local _) (graded_local _) (local_pair ij) c d hc hd

end Onsiteability.Cut
