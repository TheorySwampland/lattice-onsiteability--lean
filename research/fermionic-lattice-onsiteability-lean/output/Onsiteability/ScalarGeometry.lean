import Onsiteability.ScalarCore

/-! # All remaining spatial conditions for one measurement, independent of the torus -/

noncomputable section
namespace Onsiteability
open Density Plaquette Face
open scoped Classical

variable {G B : Type} [Group G] [Group B] [Fintype B] {e : Extension G B} {s : Section e}
  {f : Family G} {D : Disk} {A : Arc} {L r j k n d h N K : ℕ} {b : Blocking L}
  {a y : B → B → Density.Rule (Grid d → B) Angle} {v : B → Density.Rule (Grid d → B) Angle}
  {c : B → B → B → Density.Rule (Grid d → B) Angle}
  {W : Circuit} {u U₀ : Site → G →* U} {Y : G → U}
  {p : ∀ i, Resolution (b.net f.cell i) B}
  {P : Resolution ((torus L).sup (b.net f.cell)) (torus L → B)}

def scalarWidth (n d h : ℕ) := 2*n*d + 2*n*d*h
def scalarArcCost (n d h : ℕ) := arcCost (2*n*d) (2*n*d) h

def ScalarGeometry (D : Disk) (A : Arc) (r j n d h : ℕ) : Prop :=
  D.Long (margin r) A ∧ (D.sites 0).Nonempty ∧
  ∃ (M : Finset Site) (l : ℤ) (i m : ℕ) (t : ℝ),
    buffer (margin r) ≤ t ∧ t+buffer (margin r) ≤ A.length ∧
    m+8*(j*j) ≤ margin r ∧
    (∀ z : Cut, z.inside = D.sites 0 →
      Layout D z A t M l i (2*n*d) d (2*n*d) h m) ∧
    Covers (patch (D.sites 0) (D.core (margin r)) (j*j)) M (2*n*d*d) (scalarWidth n d h)

theorem Face.bundled_inside (fit : FitsDisk D L r) (K : ℕ) (B : Type) :
    (bundled L K B).inside D = D.sites 0 := by
  let z := bundled L K B
  refine Finset.Subset.antisymm (z.inside_subset D) fun i hi ↦ ?_
  have a : i ∈ z.anchor := fit.subset hi
  have m : z.block i ⊆ D.sites 0 := Finset.singleton_subset_iff.mpr hi
  exact (z.whole_block a).mpr m (z.rooted _ a)

theorem Blocking.TestFrame.measured [NeZero N]
    (frame : b.TestFrame e f U₀ D W r j k) (same : b.inside D = D.sites 0)
    (plan : ScalarGeometry D A r j n d h)
    (hd : 0 < d) (pn : 0 < n) (vol : 0 < L) (eq : L = 2*n*d*d*N)
    (step : Density.BlockLift d v a y c) (rad : ScalarRange d h v a y c)
    (reg : Registers e (b.net f.cell) (torus L) p u Y) (pat : IsPattern p P)
    (bulk : coloringBound (scalarWidth n d h)+1 ≤ r)
    (arc : 8*sectorCost j (scalarArcCost n d h)*sectorCost j (scalarArcCost n d h) ≤ margin r)
    {t : B → Angle}
    (test : ∀ g, InputPhase P (act (value W) (f.op L (lift s g) * b.product U₀ (lift s g)))
      (Y (lift s g)) (fun x ↦ t g + total (d*N) (coarseTorus vol n d x) (v g))) :
    ScalarTrial s f d a y c D (margin r) A := by
  obtain ⟨len,non,M,l,i,m,t₀,lo,up,hm,lay,cov⟩ := plan
  have pl := lay (b.cut D) same
  have sub := (b.inside_subset D).trans frame.fit.subset
  rw [← same] at non cov
  obtain ⟨x,hx⟩ := non
  let o : b.inside D := ⟨x,hx⟩
  obtain ⟨V,Q,a₁,a₂,a₃,p₀,_,_,read,mov⟩ := reg.retained s sub o n d
  refine frame.scalar step rad (by positivity) hd pl read a₁ le_rfl mov a₂ ?_
    len lo up bulk hm arc
  exact scalar_core (X := fun g ↦ act (value W) (f.op L g * b.product U₀ g))
    vol eq sub o (Finset.filter_subset _ _) reg.sep pat p₀ mov a₃ rad.1 pl.bulk cov test

end Onsiteability
