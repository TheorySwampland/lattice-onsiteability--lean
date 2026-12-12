import Onsiteability.GradeReady

/-! # An installed finite-volume grid provides one whole physical graded disk -/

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

theorem Setup.Uses.grade_trial [NeZero N] {L : Setup S q b C (d*N)}
    (h : L.Uses V α) (hq : RegularCopy e q) (hk : 0 < D) (size : vertexSize b r j m ≤ n)
    (step : Degree.BlockLift d (inputBits V) u t c) (rad : GradeRange a u t c)
    (ready : GradeReady s₀ B D n a d m i ρ)
    (hl : 0 < l) (eq : D₀ = disk (2*n*d) l s₀.slack) (big : 2*(l+1+1) < N)
    (per : GradePeriod n a d (relativeCost n m) (2*n*(d*N)))
    (vol : InputVolume f D₀ (2*n*(d*N)) ρ i) (p : Letters e (2*n*(d*N)) I) :
    GradeTrial s f d c D₀ (margin ρ) (eastArc D₀) := by
  let L₀ := 2*n*(d*N)
  have hp : 0 < 2*n*d := by have := NeZero.pos d; positivity
  have pos : 0 < 2*n*(d*N) := by have := NeZero.pos N; have := NeZero.pos d; positivity
  obtain ⟨P,pat⟩ := pattern_readout p.single (torus L₀) (register_geo B).separated
  let panel := actualPairs P f.cell D pn size (show 2 ≤ N by omega) per.pairs
  have wire : Wired panel := ⟨fun _ ↦ rfl,⟨p.array pat s f.cell D⟩⟩
  have ch := zone_chart (N := N) (d := d) f.cell D B pn size
  obtain ⟨W,hw,form⟩ := L.firstPair_schedule p size per.control pat pos
  have ins : ((bundled L₀ D B).cut D₀).inside = D₀.sites 0 := bundled_inside vol.fit D B
  have stat (g : B) := L.target_motion p (lift s g)
  have mov := Letters.target (p := p) (T := L.T) pat L.pad.ref.1 s
  have norm (g : B) := L.target_zones p (lift s g)
  obtain ⟨Y,F,J,Q,imp,ag,pr,pieces,law,ar⟩ := wire.round_program
    (Z := L.target p ∘ lift s) (v := pos) rad step hp ch big eq ins vol.fit vol.large
    ready.sized ready.allows per stat mov norm (L.relative_group p hw)
    (L.relative_motion p hw) (h.relative_profile (p := p) size step pat pos form) f.cell
  have sl : 2*n*d ≤ s₀.slack := (Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans ready.sized.width)
  obtain ⟨A,E,dis,left,right,read⟩ := physical_score (Z := L.target p ∘ lift s)
    (C := fun g h ↦ F g h * J g h) hp hl sl big eq ins vol.fit vol.large ready.cap ready.pitch
    ch (recorded_geo f.cell D B).separated (register_boson B _) stat mov norm pr ar
  have room := split_room vol.large
  exact vol.grade_trial (p := p) (X := L.A) (Z := L.T) (s := s) (Y := Y)
    ready.frame hk (L.products hq p) L.pad.ref.1 hw stat imp ag (east_long vol.large)
    room.1 room.2 pieces law dis left right read

end Onsiteability.Face
