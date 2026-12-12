import Onsiteability.InstalledTail

/-!
# Three outstanding comparisons and their exact logical consequence

The only data in InstalledTail are the chosen site representations,
geometry, vertex equation and installation at every sufficiently large
size. No disk comparison, reset locality or scalar answer is a field.
-/

noncomputable section
namespace Onsiteability
open Face Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}
variable [Fintype B] {H : Setup S q b C M}

def Face.Setup.ResetLocal (H : Setup S q b C M) (α : VertexPhase B)
    (u t : Bits B) (d : ℕ) [NeZero d] : Prop :=
  ∃ (a R : ℕ) (_ : NeZero R) (P : Setup S q b C (d*R)),
    P.Uses H.rule α ∧ 2*a < R ∧ ∃ K : ℕ, ∀ (N : ℕ) [NeZero N], K ≤ N →
      ∃ L : Setup S q b C (d*N), L.Uses H.rule α ∧
        P.ResetComparison L H.rule u t (fun _ ↦ 1) a

namespace Face.Setup.InstalledTail
variable (p : H.InstalledTail α)
include p

theorem density (erase : Erases H.rule d u t) (h : H.ResetLocal α u t d) :
    ∃ F, DensityTail s S q b C H.rule α u t d F := by
  obtain ⟨a,R,i,P,m,hR,y⟩ := h
  obtain ⟨δ,_,z⟩ := m.recover_density p.1 p.2.2.2.2.1 erase hR y
  exact ⟨_,z⟩

theorem scalar_class (erase : Erases H.rule d u t) (h : H.ResetLocal α u t d) :
    ∃ F z a₁ a₂ c, DensityTail s S q b C H.rule α u t d F ∧
      Lifts (recenter F z) a₁ a₂ c ∧
      (∀ g h k l, d₃ pull c g h k l = const (Grid d → B) (strong 1 c g h k l)) ∧
      (∀ g h k l m, d₄ Density.trivial (strong 1 c) g h k l m = 0) := by
  obtain ⟨F,y⟩ := p.density erase h
  obtain ⟨z,u,v,c,t⟩ := y.laws.lifts 1
  exact ⟨F,z,u,v,c,y,t,t.constant 1,t.cocycle 1⟩

/-- All three premises apply to this exact installation. The last test
can use any one lift of the common density. -/
theorem sufficient (h : Admissible e f) (he : Central e)
    (third : ∃ x y c, Degree.Lifts (inputBits H.rule) x y c ∧ Degree.StrongZero c)
    (same : let d := Nat.card B
            let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
            ∀ u t, Erases H.rule d u t → H.ResetLocal α u t d)
    (fourth : let d := Nat.card B
              let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
              ∀ u t, Erases H.rule d u t → ∀ F, DensityTail s S q b C H.rule α u t d F →
                ∃ z a₁ a₂ c, Lifts (recenter F z) a₁ a₂ c ∧ InImage s (strong 1 c)) :
    StablyOnsite e f := by
  let _ : NeZero (Nat.card B) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  obtain ⟨x,y,c,l,z⟩ := third
  obtain ⟨u,t,v⟩ := p.primitive l z
  obtain ⟨F,k⟩ := p.density v (same u t v)
  obtain ⟨_,_,_,_,m,i⟩ := fourth u t v F k
  exact k.single h he p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 v 1 m i

end Face.Setup.InstalledTail
end Onsiteability
