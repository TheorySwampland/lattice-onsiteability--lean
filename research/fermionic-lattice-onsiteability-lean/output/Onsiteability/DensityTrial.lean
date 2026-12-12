import Onsiteability.InputVolumes

/-! # Measuring the extracted density on any disk with the stated window bounds -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N K j r k m n b a h l i : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
  {S : Mesh s f K j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
  {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B}
  {u t : Bits B} [Fintype B]
  {F : B → Density.Rule (Grid d → B) Angle} {z : B → Angle}
  {A E : B → B → Density.Rule (Grid d → B) Angle}
  {c : B → B → B → Density.Rule (Grid d → B) Angle}
  {D : Disk} {J : Arc}

theorem DensityTail.trial (p : DensityTail s S q b C V α u t d F)
    (he : Central e) (hq : RegularCopy e q) (hk : 0 < K) (size : vertexSize b r j m ≤ n)
    (erase : Erases V d u t) (bd : Bounds a u t)
    (step : Density.BlockLift d (recenter F z) A E c)
    (rad : ScalarRange d h (recenter F z) A E c)
    (vol : InputVolumes f i) (space : ScalarRoom B K l (totalCost n 0 a d) i n d h)
    (large : D.Large (margin l)) (geo : ScalarGeometry D J l (totalCost n 0 a d) n d h) :
    ScalarTrial s f d A E c D (margin l) J := by
  obtain ⟨T,y⟩ := p
  have pd := NeZero.pos d
  obtain ⟨N,pN,k',color,hL⟩ := vol.scalar large pn pd S.period a T
  let _ : NeZero N := ⟨by omega⟩
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos pd (by omega))⟩
  obtain ⟨L,δ,u₁,law,den⟩ := y (d*N) k'
  obtain ⟨I,_,⟨p⟩⟩ := letters s he (2*n*(d*(d*N)))
  obtain ⟨W,δ',g⟩ := u₁.quantum hq size erase bd color
    (pN.trans (Nat.le_mul_of_pos_left _ pd)) p
  have eq := (u₁.explicit_law hq size erase).2.unique law g.2.2.2.1
  subst δ'
  refine hL.trial (X := L.A) (Y := L.T) (p := p) space geo pd pn hk step rad
    (L.products hq p) L.pad.ref.1 g.2.1 den ?_
  intro g' i'
  obtain ⟨_,_,_,a⟩ := g.2.2.2.2.2 g' i'
  exact a

/-- Geometry alone, with the requested separation chosen after the fixed costs. -/
def RoundTrials (j n d h : ℕ) :=
  ∃ R, ∀ r ≥ R, ∀ N ≥ margin r, ∃ (D : Disk) (A : Arc),
    D.Large N ∧ D.Long N A ∧ ScalarGeometry D A r j n d h

theorem DensityTail.round [Finite G] (p : DensityTail s S q b C V α u t d F)
    (he : Central e) (hf : Admissible e f) (hq : RegularCopy e q) (hk : 0 < K)
    (size : vertexSize b r j m ≤ n) (erase : Erases V d u t)
    (step : Density.BlockLift d (recenter F z) A E c)
    (round : ∀ j h, RoundTrials j n d h) :
    ScalarDisks s f d A E c := by
  obtain ⟨h,rad⟩ := scalar_range d (recenter F z) A E c
  obtain ⟨a,bd⟩ := bounds u t
  obtain ⟨i,vol⟩ := hf.input_volumes
  obtain ⟨r₁,room⟩ := scalar_room B K (totalCost n 0 a d) i n d h
  obtain ⟨r₂,geo⟩ := round (totalCost n 0 a d) h
  apply ScalarTrial.cofinal
  intro r₀
  let l := max r₀ (max r₁ r₂)
  refine ⟨margin l,by unfold margin l; omega,fun N hN ↦ ?_⟩
  obtain ⟨D,J,d₁,d₂,t₀⟩ := geo l (by unfold l; omega) N hN
  exact ⟨D,J,d₁,d₂,p.trial he hq hk size erase bd step rad vol
    (room l (by unfold l; omega)) (d₁.lower hN) t₀⟩

end Onsiteability.Face
