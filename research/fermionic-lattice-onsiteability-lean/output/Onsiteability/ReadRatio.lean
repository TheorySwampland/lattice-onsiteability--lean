import Onsiteability.LocalIncrement
import Onsiteability.FullScalar

/-!
# Reading a common density from off-diagonal matrix units

Use the adjoint action on a nonzero column between a field and its
one-site reset. No division by a matrix entry, logarithm, or global
choice of a scalar lift of that adjoint action is needed.
-/

noncomputable section
namespace Onsiteability.Interaction
open Density Texture

theorem conjugate_entry {D : U} {P Q X : Op} {a b : Angle}
    (ha : Eigen D P a) (hb : Eigen D Q b) (hq : star Q = Q)
    (hp : P*X = X) (hx : X*Q = X) :
    conjugate D X = scalar (a-b)*X := by
  have h₁ : D.val * X = scalar a * X := by
    have h := congrArg (fun Y ↦ Y * X) (show D.val * P = scalar a * P from ha)
    simpa only [mul_assoc,hp] using h
  have h₂ : X * star D.val = X * scalar (-b) := by
    have h := congrArg star (show D.val * Q = scalar b * Q from hb)
    rw [star_mul,star_mul,hq,star_scalar] at h
    have he := congrArg (fun Y ↦ X * Y) h
    simpa only [← mul_assoc,hx] using he
  rw [conjugate_apply,h₁,mul_assoc,h₂,(scalar_comm _ X).symm.eq,← mul_assoc,
    sub_eq_add_neg,scalar_add]

theorem relative_eigen {A V : U} {P : Op} {a : Angle}
    (h : A.val * P = scalar a * (V.val * P)) : Eigen (V⁻¹ * A) P a := by
  change star V.val * A.val * P = scalar a * P
  rw [mul_assoc,h,← mul_assoc,(scalar_comm _ _).symm.eq,mul_assoc,
    ← mul_assoc (star V.val),V.property.1,one_mul]

variable {L I : Type} [Fintype I] {n d r : ℕ} {net : Site → Region}
  (p : Readout L I net (d*n) d n r)

/-- The physical matrix-unit ratio when resetting label v to the background. -/
def Observed (D : U) (o : L) (f : Density.Rule L Angle) : Prop :=
  ∀ (x : Square n → L) (v : Square n), ∃ (i j : I) (X : Op),
    (fun w ↦ p.label i (rep w)) = x ∧
    (fun w ↦ p.label j (rep w)) = Function.update x v o ∧
    X ≠ 0 ∧ p.P i * X = X ∧ X * p.P j = X ∧
    conjugate D X = scalar (evaluate (fun z ↦ x (v + reduce n z)) f) * X

variable {p} {D : U} {o : L} {f : Density.Rule L Angle} {H : (Square n → L) → Angle}

theorem Observed.increment (h : Observed p D o f)
    (hd : ∀ i, Eigen D (p.P i) (H (fun v ↦ p.label i (rep v)))) : Increment o f H := by
  intro v x
  obtain ⟨i,j,X,hi,hj,hn,hp,hq,hx⟩ := h x v
  rw [conjugate_entry (hd i) (hd j) (p.adj j) hp hq,hi,hj] at hx
  exact scalar_cancel hn hx

theorem Observed.total [NeZero n] {k : ℕ} (h : Observed p D o f) (hf : Depends k f) (hn : 4*k < n)
    (hd : ∀ i, Eigen D (p.P i) (H (fun v ↦ p.label i (rep v)))) (i : I) :
    H (fun v ↦ p.label i (rep v)) = H (fun _ ↦ o) + Density.total n (p.label i) (density o f) :=
  (h.increment hd).total hf hn (p.periodic i)


theorem field_at [NeZero n] {w : Config L} (hw : Density.Periodic n w) (z : Site) :
    w (rep (reduce n z)) = w z := by
  have h₀ : rep (0 : Square n) = 0 := by simp [rep]
  simpa only [zero_add,h₀] using periodic_at hw 0 z

/-- One nonzero connector for each reset already detects every product sector. -/
theorem Observed.full [NeZero n] (h : Observed p D o f) : p.Full := by
  intro w hw
  obtain ⟨i,j,X,hi,_,hne,hx,_⟩ := h (fun v ↦ w (rep v)) 0
  refine ⟨i,funext fun z ↦ ?_,fun hz ↦ hne ?_⟩
  · exact (field_at (p.periodic i) z).symm.trans
      ((congrFun hi (reduce n z)).trans (field_at hw z))
  · rw [hz,zero_mul] at hx
    exact hx.symm

end Onsiteability.Interaction
