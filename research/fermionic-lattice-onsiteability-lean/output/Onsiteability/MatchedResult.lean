import Onsiteability.CommonTrial

/-! # Paired physical measurements from the original vanishing hypothesis -/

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

/-- Keep the two lifts, the erasure and its actual density together with
their simultaneous physical trials and the measured cohomology conclusions. -/
def Setup.Matched (H : Setup S q b C M) (α : VertexPhase B) : Prop :=
  let d := Nat.card B
  let _ : NeZero d := ⟨Nat.card_pos.ne'⟩
  ∃ x y c u t u₀ t₀ F z a₁ a₂ c₀ A E,
    Degree.Lifts (inputBits H.rule) x y c ∧ Degree.BlockLift d (inputBits H.rule) u t c ∧
    Erases H.rule d u₀ t₀ ∧ DensityTail s S q b C H.rule α u₀ t₀ d F ∧
    Lifts (recenter F z) a₁ a₂ c₀ ∧ Density.BlockLift d (recenter F z) A E c₀ ∧
    MatchedDisks s f d c A E c₀ ∧ Degree.StrongZero c ∧ InImage s (strong 1 c₀)

theorem Setup.InstalledTail.matched (p : H.InstalledTail α)
    (hf : Admissible e f) (he : Central e) (w : Vanishing s f) : H.Matched α := by
  let _ : NeZero (Nat.card B) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨x,y,c,l,_,_,after⟩ := p.two_lifts hf
  obtain ⟨u,t,g⟩ := l.clear 1
  have κ := w.raised_grade he hf l 1 (p.grade_disks he hf g)
  obtain ⟨u₀,t₀,F,z,a₁,a₂,c₀,erase,den,aux,_⟩ := after κ
  obtain ⟨A,E,sc⟩ := aux.clear 1
  have both := p.match_trials hf he w g erase den sc
  exact ⟨x,y,c,u,t,u₀,t₀,F,z,a₁,a₂,c₀,A,E,l,g,erase,den,aux,sc,both,
    w.raised_grade he hf l 1 both.tests.1,w.raised_scalar he hf sc aux 1 both.tests.2⟩

theorem matched_disks (he : Central e) (hf : Admissible e f) (w : Vanishing s f) :
    ∃ (q : Site → G →* U) (D j r k m b n : ℕ) (pn : 0 < n)
      (v R : Site → G →* U) (X : G → U) (M : ℕ) (S : Mesh s f D j r k m pn v R X M)
      (C : EdgeRule B) (H : Setup S q b C M) (α : VertexPhase B),
      H.InstalledTail α ∧ H.Matched α := by
  obtain ⟨q,D,j,r,k,m,b,n,pn,v,R,X,M,S,C,H,α,p⟩ := w.labelled_grid he hf
  exact ⟨q,D,j,r,k,m,b,n,pn,v,R,X,M,S,C,H,α,p,p.matched hf he w⟩

end Onsiteability.Face
