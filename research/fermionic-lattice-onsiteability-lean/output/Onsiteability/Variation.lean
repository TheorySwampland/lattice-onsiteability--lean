import Onsiteability.CoarseRatio

/-! # Comparing relative unitaries, including the output branch -/

noncomputable section
namespace Onsiteability.Face
open Density Texture

variable {X Y : Type} {J K : X → U} {F H : Y → U} {x y : X} {a b : Y}
  {w u v : U} {R : Region}

theorem variation_mul (J K : X → U) (x y : X) :
    variation (fun z ↦ J z * K z) x y =
      act (J x) (variation K x y) * variation J x y := by
  simp only [variation,act]
  group

theorem vary_conjugate (q : Interlaces w u v R) (h : (variation J x y).val ∈ localAlg R)
    (m : act w (variation J x y) = variation F a b) :
    act w (act u (variation J x y)) = act v (variation F a b) := by
  rw [← m]
  exact Subtype.ext (q _ h)

theorem vary_product (q : Interlaces w (J x) (F a) R)
    (l : (variation K x y).val ∈ localAlg R)
    (h : act w (variation J x y) = variation F a b)
    (m : act w (variation K x y) = variation H a b) :
    act w (variation (fun z ↦ J z * K z) x y) = variation (fun z ↦ F z * H z) a b := by
  rw [variation_mul,variation_mul,act_mul,h,vary_conjugate q l m]

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {n N d : ℕ} [NeZero n] [NeZero N]
  {A T A' T' : G →* U} {δ : B → (Grid (d*n) → B) → Phase}
  {δ' : B → (Grid (d*N) → B) → Phase}
  {C : (Grid (d*n) → B) → U} {D : (Grid (d*N) → B) → U}

/-- One coordinate change has to transport both variations and the same
physical conjugation on the indicated input region. -/
def Linked (A A' : G →* U) (s : Section e) (C : (Grid (d*n) → B) → U) (D : (Grid (d*N) → B) → U)
    (g : B) (x y : Grid (d*n) → B) (a b : Grid (d*N) → B) : Prop :=
  ∃ w R, (variation C x y).val ∈ localAlg R ∧ Interlaces w (A (lift s g)) (A' (lift s g)) R ∧
    act w (variation C x y) = variation D a b ∧
    act w (variation C (g • x) (g • y)) = variation D (g • a) (g • b)

omit [NeZero n] [NeZero N] in
theorem Linked.transport {g : B} {x y : Grid (d*n) → B} {a b : Grid (d*N) → B}
    (h : Linked A A' s C D g x y a b) (t : ScalarLaw s A T C δ) :
    ratio s A C g x y = ratio s A' D g a b := by
  obtain ⟨w,R,l,h,p,q⟩ := h
  have f := Pentagon.act_comm (phase_central (inputPhase δ g x * (inputPhase δ g y)⁻¹) w).symm
  rw [← t.ratio] at f
  refine f.symm.trans ?_
  rw [ratio,act_mul,vary_conjugate h l p,Pentagon.act_inv,q]
  rfl

theorem Linked.change_eq {g : B} {o : Grid d → B} {i : Square n} {j : Square N}
    {x : Square n → Grid d → B} {y : Square N → Grid d → B}
    (h : Linked A A' s C D g (board x) (board (Function.update x i o))
      (board y) (board (Function.update y j o))) (l : ScalarLaw s A T C δ)
    (p : ScalarLaw s A' T' D δ') :
    Interaction.change (reading δ g) o x i = Interaction.change (reading δ' g) o y j := by
  apply Additive.toMul.injective
  apply phase_injective
  rw [reading_change l,reading_change p]
  exact h.transport l

end Onsiteability.Face
