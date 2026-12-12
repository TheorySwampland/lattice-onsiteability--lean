import Onsiteability.DefectFlow
import Onsiteability.PhysicalComparison

/-! # The index table against any second lift agreeing in the core -/

noncomputable section
namespace Onsiteability.Restriction
open CircleNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r m R : ℕ} {a b : Restriction B}

theorem physical_table (hd : D.Large R) (hr : r ≤ m) (hR : m+16*(m*m) ≤ R)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (ha' : b.Agrees D r F s) (ec : b.cut = a.cut)
    {W : B → Circuit} (hw : ∀ g, ValidCircuit (a.cut.net D r F.cell) a.cut.inside 0 m (W g) ∧
      ∀ X ∈ localAlg ((D.core m).sup F.cell.net),
        PlaneValue F (lift s g) X (conjugate (value (W g)) X)) :
    let d := a.cut.retain D r
    let n := d.circle F.cell hd
    let w := buffer R/10
    let Θ := b.omegaBoundary D r F s
    let Z := fun g ↦ a.disk g * (b.disk g)⁻¹
    (∀ g, LocalEven n.whole (Z g) ∧ n.Range (Z g) w) ∧
    (∀ g h, LocalEven n.whole (Θ g h) ∧ n.Range (Θ g h) (6*w)) ∧
    ∀ g h t, n.flow (Z g) w t * n.flow (Z h) w t * n.flow (Θ g h) (6*w) t =
      n.flow (Z (g*h)) w t := by
  let d := a.cut.retain D r
  let n := a.cut.net D r F.cell
  let X := fun g ↦ b.disk g * (a.disk g)⁻¹
  have le : r ≤ R := by omega
  have ge := a.cut.geometric F.cell D r
  have eq : d.net D R F.cell = n := a.cut.retain_net D F.cell le
  have p (g : B) := ha.residual hr (hw g).1 (hw g).2
  have q (g : B) : LocalEven ((a.cut.belt D m).sup n) ((value (W g))⁻¹ * b.disk g) := by
    have x := (hw g).1
    rw [← ec] at x
    have t := ha'.residual hr x (hw g).2
    rw [ec] at t
    exact t
  have small (g : B) : LocalEven ((a.cut.belt D (m+8*(m*m))).sup n) (X g) :=
    physical_quotient (hw g).1 ge (p g) (q g)
  have bound (g : B) : LocalEven ((d.belt D R).sup (d.net D R F.cell)) (X g) ∧
      Bidirectional (d.net D R F.cell) d.inside (3*(m*m)) (X g) := by
    have t := (ha'.2 g).1.both
    rw [ec] at t
    rw [eq]
    exact ⟨(small g).mono (Finset.sup_mono (Cut.belt_mono (by omega))),
      (t.mul (ha.2 g).1.both.inv ge).widen (by nlinarith)⟩
  choose T loc spread agree using fun g ↦ physical_conjugator (hw g).1 ge (p g)
    ((ha.2 g).1.widen hr).both hR
  have ht (g : B) : LocalEven ((d.belt D R).sup (d.net D R F.cell)) (T g) ∧
      Bidirectional (d.net D R F.cell) d.inside (3*(m*m)) (T g) := by
    rw [eq]
    exact ⟨loc g,spread g⟩
  have law := Cut.defect_flow s hd hR a.disk X T bound ht (fun x y ↦ agree x _ (small y))
    (hb.implemented hd le)
  have ee : (fun g ↦ X g * a.disk g) = b.disk :=
    funext fun _ ↦ inv_mul_cancel_right _ _
  dsimp only at law
  have same : defect s (d.P D R F.cell) b.disk = b.omegaBoundary D r F s := by
    funext g k
    rw [Restriction.omegaBoundary,ec,Cut.P,Cut.P,eq]
    rfl
  rw [ee,same] at law
  have e' (g : B) : (X g)⁻¹ = a.disk g * (b.disk g)⁻¹ := by simp [X]
  simp only [e'] at law
  refine ⟨fun g ↦ ⟨?_,law.1 g⟩,law.2⟩
  dsimp only
  rw [← e']
  exact (bound g).1.inv

end Onsiteability.Restriction
