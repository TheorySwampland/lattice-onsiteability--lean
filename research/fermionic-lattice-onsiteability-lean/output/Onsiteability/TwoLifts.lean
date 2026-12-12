import Onsiteability.OddCyclicResult

/-!
# The two cochain extractions on the same translated vertex rule

For arbitrary finite quotients no reset hypothesis is left. The disk
identification of the three-class and of the subsequent four-class
remains separate from the constructions here.
-/

noncomputable section
namespace Onsiteability
open Face Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}
variable [Fintype B] [Finite G] {H : Setup S q b C M}

namespace Face.Setup.InstalledTail

theorem two_lifts (p : H.InstalledTail α) (h : Admissible e f) :
    ∃ x y c, Degree.Lifts (inputBits H.rule) x y c ∧
      (∀ g h k, d₂ pull c g h k = const B (Degree.strong 1 c g h k)) ∧
      (∀ g h k l, d₃ Density.trivial (Degree.strong 1 c) g h k l = 0) ∧
      (Degree.StrongZero c →
        let d := Nat.card B
        let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
        ∃ u t F z a₁ a₂ c₀, Erases H.rule d u t ∧ DensityTail s S q b C H.rule α u t d F ∧
          Lifts (recenter F z) a₁ a₂ c₀ ∧
          (∀ g h k l, d₃ pull c₀ g h k l = const (Grid d → B) (strong 1 c₀ g h k l)) ∧
          (∀ g h k l m, d₄ Density.trivial (strong 1 c₀) g h k l m = 0)) := by
  obtain ⟨_,x,y,c,w,t,v,_⟩ := p.descent
  refine ⟨x,y,c,w,t,v,fun z ↦ ?_⟩
  let _ : NeZero (Nat.card B) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  obtain ⟨u,t,e⟩ := p.primitive w z
  obtain ⟨F,z,a,b,c,l⟩ := p.scalar_class e (p.reset_local h e)
  exact ⟨u,t,F,z,a,b,c,e,l⟩

theorem two_tests (p : H.InstalledTail α) (h : Admissible e f) (he : Central e)
    (third : ∃ x y c, Degree.Lifts (inputBits H.rule) x y c ∧ Degree.StrongZero c)
    (fourth : let d := Nat.card B
              let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
              ∀ u t, Erases H.rule d u t → ∀ F, DensityTail s S q b C H.rule α u t d F →
                ∃ z a₁ a₂ c, Lifts (recenter F z) a₁ a₂ c ∧ InImage s (strong 1 c)) :
    StablyOnsite e f := by
  refine p.sufficient h he third ?_ fourth
  intro d i u t u₀
  exact p.reset_local h u₀

end Face.Setup.InstalledTail

theorem LabelledGrid.of_classes (p : LabelledGrid s f) (h : Admissible e f) (he : Central e)
    (third : ∀ c : B → B → B → F₂, (∀ g h k l, d₃ Density.trivial c g h k l = 0) →
      ∃ a, ∀ g h k, c g h k = d₂ Density.trivial a g h k)
    (fourth : ∀ c : B → B → B → B → Angle,
      (∀ g h k l m, d₄ Density.trivial c g h k l m = 0) → InImage s c) :
    StablyOnsite e f := by
  obtain ⟨q,D,j,r,k,m,b,n,pn,u,R,X,M,S,C,H,α,v⟩ := p
  obtain ⟨x,y,c,t,_,closed,_⟩ := v.two_lifts h
  refine v.two_tests h he ⟨x,y,c,t,(t.test 1).mpr (third _ closed)⟩ ?_
  intro d i u t _ F w
  obtain ⟨z,a,b,c,l⟩ := w.laws.lifts 1
  exact ⟨z,a,b,c,l,fourth _ (l.cocycle 1)⟩

end Onsiteability
