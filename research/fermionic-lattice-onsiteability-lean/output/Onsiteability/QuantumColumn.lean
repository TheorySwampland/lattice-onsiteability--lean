import Onsiteability.FullLetters

/-!
# Exact conjugation on every column of the bosonic readout

The controller preserves the label, while the common extra action
moves the input column to the actual output column.
-/

noncomputable section
namespace Onsiteability
open SignWord

theorem replace_column {P Q : Op} {C v R : U} (h : OnColumn Q C v)
    (m : Q * (R.val * P) = R.val * P) : OnColumn P (v*R) (C*R) := by
  change v.val * R.val * P = C.val * R.val * P
  have e := congrArg (fun X ↦ X * (R.val * P)) (show C.val * Q = v.val * Q from h)
  simpa only [mul_assoc,m] using e.symm

theorem control_column {P Q : Op} {C u v A T w : U} {z : Phase}
    (a : OnColumn P C u) (b : OnColumn Q C v) (m : Q * (w.val * P) = w.val * P)
    (c : Commute w u) (d : Commute T.val Q) (k : v⁻¹ * A * u = phase z * T) :
    Q * ((T*w).val * P) = (T*w).val * P ∧
      OnColumn P (C⁻¹ * (A*w) * C) (phase z * (T*w)) := by
  have t : Q * ((T*w).val * P) = (T*w).val * P := by
    change Q * (T.val * w.val * P) = T.val * w.val * P
    rw [mul_assoc T.val,← mul_assoc Q,d.symm.eq,mul_assoc,m]
  refine ⟨t,?_⟩
  have g : (A*w)*u = phase z * (v * (T*w)) := by
    rw [mul_assoc A,c.eq,← mul_assoc,← mul_assoc v T,← mul_assoc (phase z),← mul_assoc (phase z) v,
      (phase_central z v).eq,mul_assoc v,← k]
    group
  have y := a.left (A*w)
  rw [g] at y
  have p := (y.trans ((replace_column b t).left (phase z))).left C⁻¹
  rw [← mul_assoc,← mul_assoc C⁻¹ (phase _),(phase_central _ _).symm.eq,
    mul_assoc (phase _),inv_mul_cancel_left] at p
  exact p

namespace Face
variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {L : ℕ}

variable {n N D : ℕ} {c : Cell} {s : Section e} {J : (Grid N → B) → U}
  {A T : G →* U} {δ : B → (Grid N → B) → Phase}

def inputPhase (δ : B → (Grid N → B) → Phase) (g : B) (z : Grid N → B) := δ g (g • z)

theorem ScalarLaw.column (law : ScalarLaw s A T J δ)
    (p : Letters e (2*n*N) I) (pn : 0 < n) (pN : 0 < N)
    (a : ∀ z, LocalEven ((torus (2*n*N)).sup (balanced c D B)) (J z))
    (t : Onsite e ((torus (2*n*N)).sup (balanced c D B)) T)
    {C : U} (h : ∀ i, OnColumn (p.joint.P i) C (J (onGrid N (p.field i))))
    (g : G) (i : I) :
    ∃ j, p.field j = e.rightHom g • p.field i ∧
      p.joint.P j * ((T g * p.action g).val * p.joint.P i) = (T g * p.action g).val * p.joint.P i ∧
      OnColumn (p.joint.P i) (C⁻¹ * (A g * p.action g) * C)
        (phase (inputPhase δ (e.rightHom g) (onGrid N (p.field i))) * (T g * p.action g)) := by
  obtain ⟨j,y,z⟩ := p.permutes pn pN c D g i
  change p.field j = e.rightHom g • p.field i at y
  have c' := (p.genuine.1 g).commute (a (onGrid N (p.field i)))
    (Prod.disjoint_iff.mp (register_sep ..).symm)
  have v := (p.reader pn pN c D).2 j _ (t.1 g)
  refine ⟨j,y,control_column (h i) (h j) z c' v ?_⟩
  rw [y,grid_smul,inputPhase,← law.2.2 g (e.rightHom g • onGrid N (p.field i)),inv_smul_smul]

omit [Fintype B] in
theorem ScalarLaw.input_law (h : ScalarLaw s A T J δ) (g k : B) (z : Grid N → B) :
    inputPhase δ (g*k) z = inputPhase δ k z * inputPhase δ g (k • z) := by
  rw [inputPhase,h.2.1,mul_smul,inv_smul_smul,mul_comm]
  rfl

end Face
end Onsiteability
