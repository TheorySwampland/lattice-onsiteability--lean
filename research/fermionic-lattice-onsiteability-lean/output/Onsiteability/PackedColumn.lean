import Onsiteability.ExternalPhase

/-! # Each device assignment selects an actual column of the control program -/

noncomputable section
namespace Onsiteability.Face
open Plaquette Density
open scoped Classical

variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {L n N d : ℕ} {w : U} {net : Site → Region}
  {l : ∀ i, Resolution (net i) B} {p : Letters e L I}
  {P : Resolution ((torus L).sup net) (torus L → B)}

def torusField {L : ℕ} (h : 0 < L) (q : ℕ) (x : torus L → B) : Config B :=
  fun z ↦ x ⟨wrap L (shift q z),wrap_mem h _⟩

theorem Copies.select (m : Copies p w l) (b : IsPattern l P) (x : torus L → B) :
    ∃ i, (∀ y : torus L, p.read i y = x y) ∧
      conjugate w (p.joint.P i) * P.P x = P.P x := by
  let t : Site → B := fun y ↦ if hy : y ∈ torus L then x ⟨y,hy⟩ else 1
  have eq (y : torus L) : t y = x y := dite_eq_left y.property
  have h (y) (hy : y ∈ torus L) :
      (p.single y).P (t y) * conjugate w⁻¹ (P.P x) = conjugate w⁻¹ (P.P x) := by
    have u := b.single x ⟨y,hy⟩
    rw [← show t y = _ from eq ⟨y,hy⟩,m _ hy] at u
    have v := congrArg (conjugate w⁻¹) u
    rw [map_mul,← conjugate_mul w⁻¹ w,inv_mul_cancel,conjugate_one] at v
    exact v
  obtain ⟨i,y,z⟩ := p.select t _ h
  refine ⟨i,fun j ↦ (y _ j.property).trans (eq j),?_⟩
  have u := congrArg (conjugate w) z
  rw [map_mul,← conjugate_mul w w⁻¹,mul_inv_cancel,conjugate_one] at u
  exact u

theorem Copies.field {p : Letters e (2*n*N) I}
    {P : Resolution ((torus (2*n*N)).sup net) (torus (2*n*N) → B)}
    (m : Copies p w l) (b : IsPattern l P) (v : 0 < 2*n*N) (x : torus (2*n*N) → B) :
    ∃ i, p.field i = torusField v (2*n) x ∧ conjugate w (p.joint.P i) * P.P x = P.P x := by
  obtain ⟨i,a,t⟩ := m.select b x
  exact ⟨i,funext fun z ↦ a ⟨_,wrap_mem v (shift (2*n) z)⟩,t⟩

theorem turn_column {P Q : Op} {u v : U} {z : Angle}
    (a : u.val * P = scalar z * (v.val * P))
    (h : conjugate w P * Q = Q) :
    (act w u).val * Q = scalar z * ((act w v).val * Q) := by
  have e := congrArg (conjugate w) a
  simp only [map_mul,act_scale] at e
  have r := congrArg (fun Z ↦ Z * Q) e
  simpa only [act_val,mul_assoc,h] using r

end Onsiteability.Face
