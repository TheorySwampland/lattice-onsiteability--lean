import Onsiteability.SetupTrial

/-! # Cofinal physical graded disks for every blocked lift on the installed grid -/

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
variable [Finite G]

theorem Setup.InstalledTail.grade_disks (p : H.InstalledTail α)
    (he : Central e) (hf : Admissible e f) (step : Degree.BlockLift d (inputBits H.rule) u t c) :
    GradeDisks s f d c := by
  have pd := NeZero.pos d
  have hp : 0 < 2*n*d := by positivity
  obtain ⟨a,rad⟩ := grade_range u t c
  obtain ⟨i,vol⟩ := hf.input_volumes
  obtain ⟨s₀,r₁,room⟩ := grade_ready B D n a d m i
  apply GradeTrial.cofinal
  intro r₀
  let ρ := max r₀ r₁
  refine ⟨margin ρ,by unfold margin ρ; omega,fun z hz ↦ ?_⟩
  obtain ⟨l,hl,hD⟩ := disk_size hp z s₀.slack
  obtain ⟨N,big,bound,per,x⟩ := vol.grade (hD.lower hz) pn pd S.period a (relativeCost n m) l M
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨L,y⟩ := p.2.2.2.2.2.2 (d*N) bound
  obtain ⟨I,_,⟨w⟩⟩ := letters s he (2*n*(d*N))
  exact ⟨_,_,hD,east_long hD,y.grade_trial p.1 p.2.2.1 p.2.2.2.2.1 step rad
    (room ρ (le_max_right ..)) hl rfl big per x w⟩

theorem Setup.InstalledTail.stably_of_measurements (p : H.InstalledTail α)
    (hf : Admissible e f) (he : Central e) (w : Vanishing s f) :
    StablyOnsite e f := by
  apply p.sufficient_of_grade hf he w
  let _ : NeZero (Nat.card B) := ⟨Nat.card_pos.ne'⟩
  exact fun _ _ _ _ _ _ h ↦ p.grade_disks he hf h

end Onsiteability.Face
