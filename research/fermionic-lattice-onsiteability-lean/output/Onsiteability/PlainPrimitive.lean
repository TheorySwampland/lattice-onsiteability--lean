import Onsiteability.PlainFlow

/-!
# A primitive read from the actual relative unitaries

The left side of the multiplication relation uses only the original
physical net. Both temporary lifts and their comparison remain explicit.
-/

noncomputable section
namespace Onsiteability

def IndexSquare (x : ℚ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (x = (a:ℚ)^2 / (b:ℚ)^2 ∨ x = 2*(a:ℚ)^2 / (b:ℚ)^2)

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {D : Disk} {r m R L : ℕ} {a b : Restriction B}

theorem Restriction.plain_primitive (hd : D.Large R) (hr : r ≤ m) (hR : m+16*(m*m) ≤ R)
    (ha : a.Agrees D r f s) (hb : a.BoundaryValid D r f s)
    (hs : (plainCut D).inside ⊆ a.cut.inside) (hb' : b.Agrees D r f s) (ec : b.cut = a.cut)
    (theta : b.omegaBoundary D r f s = f.theta s L (D.sites 0))
    (v : ∀ g k, Bidirectional f.cell.net (D.sites 0) (3*(m*m)) (f.theta s L (D.sites 0) g k))
    {W : B → Circuit} (hw : ∀ g, ValidCircuit (a.cut.net D r f.cell) a.cut.inside 0 m (W g) ∧
      ∀ X ∈ localAlg ((D.core m).sup f.cell.net),
        PlaneValue f (lift s g) X (conjugate (value (W g)) X)) :
    let n := (plainCut D).circle f.cell hd
    let z := (a.cut.retain D r).circle f.cell hd
    let w := buffer R/10
    let X := fun g ↦ a.disk g * (b.disk g)⁻¹
    let Θ := f.theta s L (D.sites 0)
    (∀ g k, LocalEven n.whole (Θ g k) ∧ n.Range (Θ g k) w) ∧
    ∃ ρ : B → ℚ, (∀ g, 0 < ρ g) ∧ ρ 1 = 1 ∧ (∀ g, IndexSquare (ρ g)) ∧
      (∀ g t, ρ g = z.flow (X g) w t) ∧
      ∀ g k t, ρ g * ρ k * n.flow (Θ g k) w t = ρ (g*k) := by
  let n := (plainCut D).circle f.cell hd
  let z := (a.cut.retain D r).circle f.cell hd
  let w := buffer R/10
  let X := fun g ↦ a.disk g * (b.disk g)⁻¹
  have bnd : 16*w ≤ D.circumference := by unfold w; linarith [hd.long,buffer_pos R]
  have pos : 0 ≤ w := div_nonneg (buffer_pos R).le (by norm_num)
  obtain ⟨x,y,H⟩ := physical_table hd hr hR ha hb hb' ec hw
  rw [theta] at y H
  have down (g k : B) := Disk.physical_flow (z := a.cut.retain D r) hd hR hs
    (v g k) (y g k).1 (y g k).2
  let ρ := fun g ↦ z.flow (X g) w 0
  have u (g : B) : 0 < ρ g := z.flow_pos _ _ _
  have m (g : B) (t : ℝ) : ρ g = z.flow (X g) w t := (x g).2.uniform pos bnd 0 t
  have law (g k : B) (t : ℝ) :
      ρ g * ρ k * n.flow (f.theta s L (D.sites 0) g k) w t = ρ (g*k) := by
    rw [m g t,m k t,m (g*k) t,← (down g k).2.2 t]
    exact H g k t
  refine ⟨fun g k ↦ ⟨(down g k).1,(down g k).2.1⟩,ρ,u,?_,fun g ↦ ?_,m,law⟩
  · have t := law 1 1 0
    rw [f.theta_one,CircleNet.flow_one pos
      (by change _ ≤ D.circumference; linarith),mul_one,one_mul] at t
    exact mul_left_cancel₀ (u 1).ne' (t.trans (mul_one _).symm)
  · exact (x g).2.shape pos (by change 6*w ≤ D.circumference; linarith) 0

end Onsiteability
