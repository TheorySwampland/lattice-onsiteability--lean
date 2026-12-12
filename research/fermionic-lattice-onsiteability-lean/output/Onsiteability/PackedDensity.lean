import Onsiteability.PackedColumn

/-! # The compiled periodic density in the single-device coordinates -/

noncomputable section
namespace Onsiteability.Face
open Plaquette Density
open scoped Classical

variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {L n N d : ℕ} {w : U} {net : Site → Region}
  {l : ∀ i, Resolution (net i) B} {p : Letters e L I}
  {P : Resolution ((torus L).sup net) (torus L → B)}
open SignWord
variable {δ : B → (Grid (d*N) → B) → Phase}
  {v : B → Density.Rule (Grid d → B) Angle}
  {X Y : G → U}

theorem column_phase {Q : Op} {u a : U} {z : Phase} {t : Angle}
    (h : OnColumn Q u (phase z * a)) (e : Additive.ofMul z = t) :
    u.val * Q = scalar t * (a.val * Q) := by
  subst t
  rw [← mul_assoc]
  exact h

omit [Fintype B] in
theorem DensityAt.shifted (h : DensityAt d N δ v) (z : B → Angle) :
    ∃ t : B → Angle, ∀ x, Periodic (d*N) x → ∀ g,
      Additive.ofMul (inputPhase δ g (onGrid (d*N) x)) =
        t g + total N (coarse d x) (recenter v z g) := by
  obtain ⟨a,b⟩ := h
  refine ⟨fun g ↦ a g + N^2 • z g,fun x hx g ↦ ?_⟩
  rw [b x hx,recenter,total_sub,total_const]
  rw [add_assoc,add_sub_cancel]

theorem Copies.density {p : Letters e (2*n*(d*N)) I}
    {P : Resolution ((torus (2*n*(d*N))).sup net) (torus (2*n*(d*N)) → B)}
    (m : Copies p w l) (b : IsPattern l P) (vol : 0 < 2*n*(d*N))
    (v₀ : DensityAt d N δ v)
    (col : ∀ g i, OnColumn (p.joint.P i) (X g)
      (phase (inputPhase δ (e.rightHom g) (onGrid (d*N) (p.field i))) * Y g))
    (s : Section e) (z : B → Angle) :
    ∃ t : B → Angle, ∀ g, InputPhase P (act w (X (lift s g))) (act w (Y (lift s g)))
      (fun x ↦ t g + total N (coarse d (torusField vol (2*n) x)) (recenter v z g)) := by
  obtain ⟨t,h⟩ := v₀.shifted z
  refine ⟨t,fun g x ↦ ?_⟩
  obtain ⟨i,u,r⟩ := m.field b vol x
  have a := col (lift s g) i
  simp only [proj_lift] at a
  dsimp only
  rw [← u]
  exact turn_column (column_phase a (h (p.field i) (p.field_periodic i) g)) r

end Onsiteability.Face
