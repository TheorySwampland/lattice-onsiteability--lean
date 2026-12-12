import Onsiteability.TimingResult

/-! # The common physical disk and arc for the two measurements -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette SignWord
open scoped Classical
variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {f : Family G} {M N D j r k m n b a d : ℕ}
  {pn : 0 < n} {v R : Site → G →* U} {X : G → U}
  {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
  {V : VertexRule B} {α : VertexPhase B}
  {u t : B → Bits B} {c : B → B → Bits B}
open Plaquette.Round
variable [NeZero d] {s₀ : GradeScale} {ρ l i : ℕ} {D₀ : Disk} {H : Setup S q b C M}
variable [Finite G] {u₀ t₀ : Bits B}
  {F : B → Density.Rule (Grid d → B) Angle} {z : B → Angle}
  {A E : B → B → Density.Rule (Grid d → B) Angle}
  {c₀ : B → B → B → Density.Rule (Grid d → B) Angle}

/-- The same disk, arc and bound carry the compatible physical witness as
well as both comparison trials. The calculated restrictions may differ. -/
def MatchedDisks (s : Section e) (f : Family G) (d : ℕ) (c : B → B → Bits B)
    (A E : B → B → Density.Rule (Grid d → B) Angle)
    (c₀ : B → B → B → Density.Rule (Grid d → B) Angle) : Prop :=
  ∀ r₀ : ℕ, ∃ r ≥ r₀, ∀ N ≥ r, ∃ (D : Disk) (a : Restriction B),
    D.Large N ∧ D.Long N (eastArc D) ∧ a.Agrees D r f s ∧ a.BoundaryValid D r f s ∧
    (∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Valid a D r I f.cell) ∧
    GradeTrial s f d c D r (eastArc D) ∧ ScalarTrial s f d A E c₀ D r (eastArc D)

omit [Finite G] [Fintype B] [NeZero d] in
theorem MatchedDisks.tests (w : MatchedDisks s f d c A E c₀) :
    GradeDisks s f d c ∧ ScalarDisks s f d A E c₀ := by
  constructor
  · apply GradeTrial.cofinal
    intro r₀
    obtain ⟨r,hr,t⟩ := w r₀
    refine ⟨r,hr,fun N hN ↦ ?_⟩
    obtain ⟨D,a,l,i,_,_,_,x,_⟩ := t N hN
    exact ⟨D,_,l,i,x⟩
  apply ScalarTrial.cofinal
  intro r₀
  obtain ⟨r,hr,t⟩ := w r₀
  refine ⟨r,hr,fun N hN ↦ ?_⟩
  obtain ⟨D,a,l,i,_,_,_,_,y⟩ := t N hN
  exact ⟨D,_,l,i,y⟩

omit [NeZero d] in
theorem same_radius (p d l w a : ℕ) :
    disk (p*d) l (w+p*a) = disk p (d*l+4*a) w := by
  unfold disk pad
  congr 1
  push_cast
  ring

theorem Setup.InstalledTail.grade_at (p : H.InstalledTail α) (he : Central e)
    (step : Degree.BlockLift d (inputBits H.rule) u t c) (rad : GradeRange a u t c)
    (vol : InputVolumes f i) (ready : GradeReady s₀ B D n a d m i ρ)
    (hl : 0 < l) (eq : D₀ = disk (2*n*d) l s₀.slack) (large : D₀.Large (margin ρ)) :
    GradeTrial s f d c D₀ (margin ρ) (eastArc D₀) := by
  obtain ⟨N,big,bound,per,x⟩ := vol.grade large pn (NeZero.pos d) S.period a (relativeCost n m) l M
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨L,y⟩ := p.2.2.2.2.2.2 (d*N) bound
  obtain ⟨I,_,⟨w⟩⟩ := letters s he (2*n*(d*N))
  exact y.grade_trial p.1 p.2.2.1 p.2.2.2.2.1 step rad ready hl eq big per x w

end Onsiteability.Face
