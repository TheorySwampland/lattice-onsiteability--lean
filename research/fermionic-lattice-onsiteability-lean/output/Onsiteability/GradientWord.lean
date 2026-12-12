import Onsiteability.Plaquette

/-!
# Gradient phases for every periodic field

The product law and polarization reduce the identity to one vertex at a
time. The base case checks the sign, not just the associated conjugation.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density.Texture

variable {T : Type} [AddCommGroup T] [DecidableEq T] [Fintype T]
  {x y : T} {f : T → Address} (hf : Function.Injective f)
  (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hopp : y ≠ -x)

theorem unit_zero (x y : T) (f : T → Address) : unit x y f 0 = 1 := product_zero _ _

omit [DecidableEq T] [Fintype T] in
theorem gradient_zero (x y : T) : gradient x y 0 = 0 := by
  funext i
  simp [gradient,step]

omit [DecidableEq T] in
theorem square_zero (x y : T) : squarePhase x y 0 = 0 := by simp [squarePhase,step]

include hf hx hy

theorem unit_add (a b : Edges T) :
    unit x y f (a+b) = sg (form x y a b) * (unit x y f a * unit x y f b) := by
  rw [unit_mul hf hx hy,← mul_assoc,sg_sq,one_mul]

theorem gradient_combine {u w : T → F₂}
    (hu : unit x y f (gradient x y u) = sg (squarePhase x y u))
    (hw : unit x y f (gradient x y w) = sg (squarePhase x y w)) :
    unit x y f (gradient x y (u+w)) = sg (squarePhase x y (u+w)) := by
  rw [gradient_add,unit_add hf hx hy,hu,hw,← sg_add,← sg_add,square_polarization]
  congr 1
  abel

include hxy hopp

/-- Equation (5) on the whole graded Hilbert space. -/
theorem unit_gradient (u : T → F₂) :
    unit x y f (gradient x y u) = sg (squarePhase x y u) := by
  have he (S : Finset T) : unit x y f (gradient x y (∑ i ∈ S, Pi.single i (u i))) =
      sg (squarePhase x y (∑ i ∈ S, Pi.single i (u i))) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,gradient_zero,unit_zero,square_zero,sg_zero]
    | @insert v S h ih =>
      rw [Finset.sum_insert h]
      refine gradient_combine hf hx hy ?_ ih
      rcases cases_bit (u v) with hv | hv
      · rw [hv,Pi.single_zero,gradient_zero,unit_zero,square_zero,sg_zero]
      · rw [hv,show Pi.single v (1 : F₂) = atom v from rfl,
          unit_gradient_atom hx hy hxy hopp hf,square_atom hx hy hxy,sg_one]
  have hu : ∑ i, Pi.single i (u i) = u := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j u
  exact hu ▸ he Finset.univ

/-- Multiplying the edge field by the change associated to a label move. -/
theorem unit_step (a : Edges T) (u : T → F₂) :
    unit x y f (a + gradient x y u) =
      sg ((∑ v, (a (E v)+a (N v)) * step x (step y u) v) + squarePhase x y u) *
        unit x y f a := by
  rw [unit_add hf hx hy,unit_gradient hf hx hy hxy hopp,form_gradient,sg_add,
    (sg_comm _ (unit x y f a)).symm.eq,mul_assoc]

end Onsiteability.Texture
