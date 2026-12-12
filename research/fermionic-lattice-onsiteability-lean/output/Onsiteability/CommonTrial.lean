import Onsiteability.MatchedDisks

/-! # Simultaneous readout with the original all-arc witness -/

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

theorem Setup.InstalledTail.match_trials (p : H.InstalledTail α)
    (hf : Admissible e f) (he : Central e) (w : Vanishing s f)
    (step : Degree.BlockLift d (inputBits H.rule) u t c)
    (erase : Erases H.rule d u₀ t₀) (den : DensityTail s S q b C H.rule α u₀ t₀ d F)
    (sc : Density.BlockLift d (recenter F z) A E c₀) :
    MatchedDisks s f d c A E c₀ := by
  have pd := NeZero.pos d
  have hp : 0 < 2*n*d := by positivity
  obtain ⟨a,rad⟩ := grade_range u t c
  obtain ⟨i,vol⟩ := hf.input_volumes
  obtain ⟨s₀,r₁,room⟩ := grade_ready B D n a d m i
  obtain ⟨h,srad⟩ := scalar_range d (recenter F z) A E c₀
  obtain ⟨b₀,bd⟩ := bounds u₀ t₀
  let J := totalCost n 0 b₀ d
  obtain ⟨r₂,space⟩ := scalar_room B D J i n d h
  obtain ⟨r₃,ok⟩ := vanishing_iff_margins.mp w
  let a₀ := 2*n*d*d + scalarWidth n d h
  let w₀ := s₀.slack + 2*n*d*a₀
  have slack : a₀ ≤ w₀ := (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_left ..)
  intro r₀
  let ρ := r₀+r₁+r₂+r₃+reachBound w₀ J
  have mh : ρ ≤ margin ρ := by unfold margin; omega
  refine ⟨margin ρ,(show r₀ ≤ ρ by unfold ρ; omega).trans mh,fun N hN ↦ ?_⟩
  obtain ⟨l,hl,hD⟩ := disk_size (by positivity : 0 < 2*n*d*d) N w₀
  have large := hD.lower hN
  obtain ⟨a₁,v₁,v₂,v₃⟩ := ok (margin ρ) ((show r₃ ≤ ρ by unfold ρ; omega).trans mh) _ large
  refine ⟨_,a₁,hD,east_long hD,v₁,v₂,?_,?_,?_⟩
  · intro I hI
    obtain ⟨t,_,ht,_⟩ := v₃ I hI _ hI.midpoint.1 hI.midpoint.2
    exact ⟨t,ht⟩
  · exact p.grade_at he step rad vol (room ρ (by unfold ρ; omega)) (by positivity)
      (same_radius _ _ _ _ a₀) large
  have g := geometry (k := h) pn pd hl rfl slack
    ((show reachBound w₀ J ≤ ρ by unfold ρ; omega).trans mh) large
  exact den.trial he p.1 p.2.2.1 p.2.2.2.2.1 erase bd sc srad vol
    (space ρ (by unfold ρ; omega)) large g

end Onsiteability.Face
