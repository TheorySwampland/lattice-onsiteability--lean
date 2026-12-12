import Onsiteability.ScalarGeometry

/-! # From one compiled periodic column law to a true physical disk test -/

noncomputable section
namespace Onsiteability.Face
open Density Plaquette SignWord
open scoped Classical
variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {f : Family G} {D : Disk} {A : Arc}
  {L r j k n d h N K : ℕ} {W : Circuit}
  {a y : B → B → Density.Rule (Grid d → B) Angle} {v : B → Density.Rule (Grid d → B) Angle}
  {c : B → B → B → Density.Rule (Grid d → B) Angle}

structure InputVolume (f : Family G) (D : Disk) (L r k : ℕ) : Prop where
  large : D.Large (margin r)
  fit : FitsDisk D L r
  valid : ∀ g, ValidCircuit f.cell.net (torus L) L k (f.volume L g)
  plane : ∀ g X, X ∈ localAlg ((D.core (margin r)).sup f.cell.net) →
    PlaneValue f g X (conjugate (f.op L g) X)

structure ScalarRoom (B : Type) (K r j k n d h : ℕ) : Prop where
  dim : (Bundle.device K (Nat.card B)).dim ≤ r
  sum : j+(k+1) ≤ r
  bulk : coloringBound (scalarWidth n d h)+1 ≤ r
  arc : 8*Blocking.sectorCost j (scalarArcCost n d h)*Blocking.sectorCost j (scalarArcCost n d h)
    ≤ margin r

variable {δ : B → (Grid (d*(d*N)) → B) → Phase}
  {p : Letters e (2*n*(d*(d*N))) I} {X Y : G → U}

theorem InputVolume.trial [NeZero N] (v₀ : InputVolume f D (2*n*(d*(d*N))) r k)
    (space : ScalarRoom B K r j k n d h) (plan : ScalarGeometry D A r j n d h)
    (hd : 0 < d) (pn : 0 < n) (hk : 0 < K)
    {z : B → Angle} (step : Density.BlockLift d (recenter v z) a y c)
    (rad : ScalarRange d h (recenter v z) a y c)
    (prod : Products e f K (2*n*(d*(d*N))) (fun g ↦ X g * p.action g) (fun g ↦ Y g * p.action g))
    (ht : ∀ g, LocalEven ((torus (2*n*(d*(d*N)))).sup (balanced f.cell K B)) (Y g))
    (hw : ValidCircuit (recorded f.cell K B) (torus (2*n*(d*(d*N)))) (2*n*(d*(d*N))) j W)
    (val : DensityAt d (d*N) δ v)
    (cols : ∀ g i, OnColumn (p.joint.P i) ((value W)⁻¹ * (X g * p.action g) * value W)
      (phase (inputPhase δ (e.rightHom g) (onGrid (d*(d*N)) (p.field i))) * (Y g * p.action g))) :
    ScalarTrial s f d a y c D (margin r) A := by
  let L := 2*n*(d*(d*N))
  have pos : 0 < L := by have := NeZero.pos N; unfold L; positivity
  obtain ⟨w,pack⟩ := packing f.cell L B hk
  obtain ⟨u,q,l,aux,m,reg,inp⟩ := pack.products prod (fun g ↦ (v₀.valid g).local_value) ht
  obtain ⟨P,pat⟩ := pattern_readout l (torus L) reg.sep
  obtain ⟨t,col⟩ := m.density (X := fun g ↦ (value W)⁻¹ * (X g * p.action g) * value W)
    (Y := fun g ↦ Y g * p.action g) pat pos val cols s z
  have frame : (bundled L K B).TestFrame e f u D (recodeCircuit w (adjCircuit W)) r j k :=
    ⟨v₀.large,v₀.fit,Bundle.bounded _ _ _ space.dim,fun x hx ↦ (aux x hx).1,v₀.valid,v₀.plane,
      pack.change hw.adj,space.sum⟩
  refine frame.measured (N := N) (t := t) (bundled_inside v₀.fit K B) plan hd pn pos
    (by simp only [L,Nat.mul_assoc]) step rad reg pat space.bulk space.arc (fun g ↦ ?_)
  rw [packed_input w (inp _)]
  exact col g

end Onsiteability.Face
