import Onsiteability.RelativeIndex

/-!
# Comparing two arbitrary restrictions on a common net

The physical circuit W is a reference on the core. It is not part of
either witness and there is no condition on its boundary index.
-/

noncomputable section
namespace Onsiteability.Restriction

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r m R : ℕ} {a b : Restriction B}

def change (a b : Restriction B) (g : B) := b.disk g * (a.disk g)⁻¹

theorem BoundaryValid.implemented (hb : a.BoundaryValid D r F s)
    (hd : D.Large R) (h : r ≤ R) (g k : B) :
    let d := a.cut.retain D r
    Implemented (d.net D R F.cell) (d.belt D R) 0 R (defect s (d.P D R F.cell) a.disk g k) := by
  obtain ⟨_,vc,eq⟩ := hb.retained hd h g k
  exact ⟨_,vc,eq⟩

theorem physical_comparison [Finite B] (hd : D.Large R) (hr : r ≤ m) (hR : m+16*(m*m) ≤ R)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (ha' : b.Agrees D r F s) (hb' : b.BoundaryValid D r F s) (ec : b.cut = a.cut)
    {W : B → Circuit} (hw : ∀ g, ValidCircuit (a.cut.net D r F.cell) a.cut.inside 0 m (W g) ∧
      ∀ X ∈ localAlg ((D.core m).sup F.cell.net),
        PlaneValue F (lift s g) X (conjugate (value (W g)) X)) :
    let d := a.cut.retain D r
    ∀ g, LocalEven ((d.belt D R).sup (d.net D R F.cell)) (a.change b g) ∧
      Bidirectional (d.net D R F.cell) d.inside (3*(m*m)) (a.change b g) ∧
      d.IndexOne D R F.cell (a.change b g) := by
  let d := a.cut.retain D r
  let n := a.cut.net D r F.cell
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
  have small (g : B) : LocalEven ((a.cut.belt D (m+8*(m*m))).sup n) (a.change b g) :=
    physical_quotient (hw g).1 ge (p g) (q g)
  have bound (g : B) : LocalEven ((d.belt D R).sup (d.net D R F.cell)) (a.change b g) ∧
      Bidirectional (d.net D R F.cell) d.inside (3*(m*m)) (a.change b g) := by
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
  have z : (fun k ↦ a.change b k * a.disk k) = b.disk := by
    funext k
    rw [change,inv_mul_cancel_right]
  refine fun g ↦ ⟨(bound g).1,(bound g).2,?_⟩
  refine Cut.relative_index s hd hR a.disk (a.change b) T bound ht
    (fun x y ↦ agree x _ (small y)) (hb.implemented hd le) ?_ g
  rw [z]
  intro x y
  have t := hb'.implemented hd le x y
  rw [ec] at t
  exact t

end Onsiteability.Restriction
