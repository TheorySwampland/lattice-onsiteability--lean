import Onsiteability.GradientWord
import Onsiteability.SectorRotation

/-!
# Rotation of a word on a fixed classical label sector

Collect the signs at each Majorana site. Their exponent is the incidence
of the selected edges at that site. The same formula is the spatial curl
in the scalar density calculation.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density.Texture

variable {T : Type} [AddCommGroup T] (x y : T)

def ends (t : T → F₂) (i : Edge T) : F₂ :=
  t i.2 + t (i.2 - if i.1 then x else y)

def incidence (a : Edges T) (v : T) : F₂ :=
  (a (E v) + a (E (v+y))) + (a (N v) + a (N (v+x)))

variable [Fintype T]

theorem sum_ends (a t : T → F₂) :
    ∑ v, a v * (t v + t (v-x)) = ∑ v, t v * (a v + a (v+x)) := by
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · have hh := Equiv.sum_comp (Equiv.addRight x) (fun v ↦ a v * t (v-x))
    simp only [Equiv.coe_addRight,add_sub_cancel_right] at hh
    exact hh.symm.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

theorem collect (a : Edges T) (t : T → F₂) :
    ∑ i, a i * ends x y t i = ∑ v, t v * incidence x y a v := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  change (∑ v, a (E v) * (t v + t (v-y))) + (∑ v, a (N v) * (t v + t (v-x))) = _
  rw [sum_ends y (fun v ↦ a (E v)),sum_ends x (fun v ↦ a (N v)),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm

variable [DecidableEq T] {V : U} {P : Op} {f : T → Address} {t : T → F₂}

theorem unit_rotates (ht : ∀ v, Rotates P V (majorana (f v)) (t v)) (a : Edges T) :
    Rotates P V (unit x y f a) (∑ v, t v * incidence x y a v) := by
  rw [← collect]
  exact product_rotation (form x y)
    (u := gate x y f) (t := ends x y t) (fun i ↦ (ht _).mul (ht _)) a

def blockSign (a b : Edges T) (u t : T → F₂) : F₂ :=
  (∑ v, (b (E v) + b (N v)) * step x (step y u) v) + squarePhase x y u +
  ∑ v, t v * incidence x y a v

/-- One exact matrix column of the desired intertwiner. The edge field b
is at the output label and a is at the input. -/
theorem unit_column (hf : Function.Injective f)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hopp : y ≠ -x)
    (ht : ∀ v, Rotates P V (majorana (f v)) (t v)) {a b : Edges T} {u : T → F₂}
    (he : a = b + gradient x y u) :
    OnColumn P (V * unit x y f a) (sg (blockSign x y a b u t) * (unit x y f b * V)) := by
  have h := (unit_rotates x y ht a).2
  have hh : unit x y f a =
      sg ((∑ v, (b (E v)+b (N v)) * step x (step y u) v) + squarePhase x y u) *
        unit x y f b := he ▸ unit_step hf hx hy hxy hopp b u
  apply h.trans
  rw [hh,mul_assoc (sg _),← mul_assoc (sg _) (sg _),← sg_add,add_comm,blockSign]
  rfl

end Onsiteability.Texture
