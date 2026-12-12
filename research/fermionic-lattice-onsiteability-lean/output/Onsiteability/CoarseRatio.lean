import Onsiteability.ResetRule

/-! # Physical operator for a one-cell reset of the coarse input -/

noncomputable section
namespace Onsiteability.Face
open Density Texture

variable {B : Type} {N d : ℕ} [NeZero N]

def board (x : Square N → Grid d → B) (i : Grid (d*N)) :=
  x ((blockEquiv d N).symm i).1 ((blockEquiv d N).symm i).2

theorem board_at (x : Square N → Grid d → B) (i : Square N) (j : Grid d) :
    board x (blockEquiv d N (i,j)) = x i j := by simp [board]

theorem board_coarse (d : ℕ) (x : Config B) :
    board (fun i : Square N ↦ coarse d x (rep i)) = onGrid (d*N) x := by
  funext j
  obtain ⟨⟨i,l⟩,rfl⟩ := (blockEquiv d N).surjective j
  rw [board_at,coarse_grid]

variable {G : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {J : (Grid N → B) → U} {A T : G →* U} {δ : B → (Grid N → B) → Phase}

def variation {Y : Type} (J : Y → U) (x y : Y) := J x * (J y)⁻¹

def ratio {Y : Type} [MulAction B Y] (s : Section e) (A : G →* U) (J : Y → U)
    (g : B) (x y : Y) :=
  act (A (lift s g)) (variation J x y) * (variation J (g • x) (g • y))⁻¹

omit [NeZero N] in
theorem ScalarLaw.forward (h : ScalarLaw s A T J δ) (g : B) (x : Grid N → B) :
    A (lift s g) * J x = phase (inputPhase δ g x) * (J (g • x) * T (lift s g)) := by
  have u := h.2.2 (lift s g) (g • x)
  rw [proj_lift,inv_smul_smul,mul_assoc] at u
  rw [inputPhase,← mul_assoc (phase _),(phase_central _ _).eq,mul_assoc,← u,mul_inv_cancel_left]

omit [NeZero N] in
theorem ScalarLaw.ratio (h : ScalarLaw s A T J δ) (g : B) (x y : Grid N → B) :
    Face.ratio s A J g x y = phase (inputPhase δ g x * (inputPhase δ g y)⁻¹) := by
  have u : act (A (lift s g)) (variation J x y) =
      A (lift s g) * J x * (A (lift s g) * J y)⁻¹ := by rw [act,variation]; group
  rw [Face.ratio,u,h.forward,h.forward,mul_inv_rev,← map_inv,
    ← mul_assoc (phase _ * _) _ (phase _),mul_assoc _ (phase _) _,
    (phase_central (inputPhase δ g y)⁻¹ _).eq]
  rw [variation,map_mul]
  group

def reading (δ : B → (Grid (d*N) → B) → Phase) (g : B) (x : Square N → Grid d → B) : Angle :=
  Additive.ofMul (inputPhase δ g (board x))

theorem reading_change {J : (Grid (d*N) → B) → U} {δ : B → (Grid (d*N) → B) → Phase}
    (h : ScalarLaw s A T J δ) (g : B) (o : Grid d → B) (i : Square N) (x : Square N → Grid d → B) :
    phase (Interaction.change (reading δ g) o x i).toMul =
      ratio s A J g (board x) (board (Function.update x i o)) := by
  rw [h.ratio,Interaction.change,reading,reading,toMul_sub,div_eq_mul_inv]
  rfl

end Onsiteability.Face
