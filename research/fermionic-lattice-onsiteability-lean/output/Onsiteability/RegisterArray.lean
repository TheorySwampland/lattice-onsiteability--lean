import Onsiteability.NeutralSchedule

/-! # The physical register bank and the actual relative unitary after two controls -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette SignWord
open scoped Classical

variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {L n N d D : ℕ} {c : Cell}
  {p : Letters e L I} {P : Resolution ((torus L).sup (register B)) (torus L → B)}

def Letters.array (p : Letters e L I) (pat : IsPattern p.single P)
    (s : Section e) (c : Cell) (D : ℕ) :
    LabelArray (recorded c D B) (register B) (torus L) P :=
  ⟨recorded_geo _ _ _,fun _ _ ↦ le_sup_right,p.single,pat,
    fun i b ↦ p.site i (lift s b),fun i _ ↦ (p.onsite i).1.1 _,
    fun i g b ↦ by rw [p.move,proj_lift]⟩

theorem Letters.target (pat : IsPattern p.single P) {T : G → U}
    (ht : ∀ g, LocalEven ((torus L).sup (balanced c D B)) (T g))
    (s : Section e) (g : B) (x : torus L → B) :
    conjugate (T (lift s g) * p.action (lift s g)) (P.P (g⁻¹ • x)) = P.P x := by
  apply pat.transport
  intro i
  rw [p.target_move ht _ _ i.property,proj_lift]
  change (p.single i).P (g * (g⁻¹ * x i)) = _
  rw [mul_inv_cancel_left]

theorem Letters.exact_field {p : Letters e (2*n*N) I}
    {P : Resolution ((torus (2*n*N)).sup (register B)) (torus (2*n*N) → B)}
    (pat : IsPattern p.single P) (pos : 0 < 2*n*N) (x : torus (2*n*N) → B) :
    ∃ i, p.field i = torusField pos (2*n) x ∧ p.joint.P i * P.P x = P.P x := by
  have h : Copies p 1 p.single := fun _ _ _ ↦ (conjugate_one _).symm
  simpa only [conjugate_one] using h.field pat pos x

theorem relative_column {X Y : Op} {W A T q u v : U} {R S : Region}
    (d : Disjoint R S) (m : X ∈ localAlg S)
    (a : LocalEven R A) (t : LocalEven R T) (k : LocalEven S q)
    (b : LocalEven R u) (l : LocalEven R v)
    (hx : OnColumn X W u) (hy : OnColumn Y W v)
    (move : conjugate (T*q) Y = X) :
    OnColumn X (W⁻¹ * (A*q) * W * (T*q)⁻¹) (u⁻¹ * A * v * T⁻¹) := by
  have c := hy.turn move
  rw [← act_act T q v, Pentagon.act_comm (k.commute l (Prod.disjoint_iff.mp d.symm))] at c
  have e := hx.flip (commute_external (Prod.disjoint_iff.mp d) b.inv.1 b.inv.2 m)
  have f := (a.mul l).mul t.inv
  have j := e.right _ (commute_external (Prod.disjoint_iff.mp d) f.1 f.2 m)
  have z := c.left (W⁻¹ * A * T⁻¹)
  rw [show W⁻¹ * A * T⁻¹ * act (T*q) W = W⁻¹ * (A*q) * W * (T*q)⁻¹ by
        simp only [act]; group,
      show W⁻¹ * A * T⁻¹ * act T v = W⁻¹ * (A*v*T⁻¹) by simp only [act]; group] at z
  rw [mul_assoc u⁻¹ A v,mul_assoc u⁻¹]
  exact z.trans j

end Onsiteability.Face
