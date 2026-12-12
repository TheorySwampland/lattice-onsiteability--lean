import Onsiteability.MeasuredScalar

/-!
# Two physical comparisons for a single installation

Each test only concerns the disk, the actual interval factors and their
columns. The choice of scalar data follows the parity erasure on this grid.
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

theorem sufficient_of_columns (p : H.InstalledTail α) (h : Admissible e f)
    (he : Central e) (z : Vanishing s f)
    (grade : let d := Nat.card B
             ∀ x y c, Degree.Lifts (inputBits H.rule) x y c →
               ∀ u t, Degree.BlockLift d (inputBits H.rule) u t c →
                 CofinalTest s f (fun i w D r I ↦ i.GradedColumns w D r I f.cell d c))
    (scalar : let d := Nat.card B
              let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
              ∀ u t, Erases H.rule d u t → ∀ F, DensityTail s S q b C H.rule α u t d F →
                ∀ Z x y c, Lifts (recenter F Z) x y c →
                  ∀ u' t', Density.BlockLift d (recenter F Z) u' t' c →
                    CofinalTest s f (fun i w D r I ↦ i.ScalarColumns w D r I f.cell d u' t' c)) :
    StablyOnsite e f := by
  let _ : NeZero (Nat.card B) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  obtain ⟨x,y,c,l,_,_,after⟩ := p.two_lifts h
  obtain ⟨r,w,t⟩ := l.clear 1
  have κ := z.measured_grade he h l 1 (Nat.card B) (grade x y c l r w t)
  obtain ⟨u,t,F,Z,a,b,c,e,L,X,_,_⟩ := after κ
  obtain ⟨r,w,y⟩ := X.clear 1
  have ι := z.measured_scalar he h y X 1 (scalar u t e F L Z a b c X r w y)
  exact L.single h he p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 e 1 X ι

end Face.Setup.InstalledTail
end Onsiteability
