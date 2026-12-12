import Onsiteability.ThreeTests
import Onsiteability.CyclicScalar

/-!
# Two parts of the comparison are automatic for an odd cyclic quotient

The remaining reset comparison is a locality statement. No conclusion
for that entire class is drawn without the geometric argument.
-/

noncomputable section
namespace Onsiteability
open Face Density Density.Texture

variable {G B X : Type} [Group G] [Group B] [Fintype B] [MulAction B X]
  {e : Extension G B} {s : Section e}

theorem Density.Degree.Lifts.odd_order {d a b : B → Bits X} {c : B → B → Bits X}
    (h : Degree.Lifts d a b c) (o : X) (p : Odd (Nat.card B)) : Degree.StrongZero c := by
  rw [Nat.card_eq_fintype_card] at p
  obtain ⟨k,t⟩ := p
  apply (h.test o).mpr
  refine ⟨weakPrimitive (Degree.strong o c),fun i j l ↦ ?_⟩
  rw [weakPrimitive_spec Density.trivial (h.cocycle o) (fun _ _ _ _ ↦ rfl),t,
    add_smul,one_smul,mul_smul,two_smul,bit_plus,zero_add]

theorem InImage.cyclic [IsCyclic B] {d : B → Density.Rule X Angle}
    {a b : B → B → Density.Rule X Angle} {c : B → B → B → Density.Rule X Angle}
    (s : Section e) (o : X) (h : Lifts d a b c) : InImage s (strong o c) := by
  obtain ⟨u,v⟩ := Density.Cyclic.primitive₄ (angle_divisible _ Fintype.card_pos) _ (h.cocycle o)
  refine ⟨fun _ _ ↦ 1,fun _ _ _ ↦ rfl,u,fun g h k l ↦ ?_⟩
  simpa only [OddEndpoint.correction,OddEndpoint.crossing_one_right,mul_one,ofMul_one,sub_zero]
    using v g h k l

variable {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X₀ : G → U}
variable {S : Mesh s f D j r k m pn v R X₀ M} {q : Site → G →* U} {C : EdgeRule B}
  {H : Setup S q b C M} {α : VertexPhase B}

theorem Face.Setup.InstalledTail.odd_cyclic [IsCyclic B] (p : H.InstalledTail α)
    (h : Admissible e f) (he : Central e) (odd : Odd (Nat.card B))
    (same : let d := Nat.card B
            let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
            ∀ u t, Erases H.rule d u t → H.ResetLocal α u t d) :
    StablyOnsite e f := by
  obtain ⟨_,x,y,c,l,_⟩ := p.descent
  refine p.sufficient h he ⟨x,y,c,l,l.odd_order 1 odd⟩ same ?_
  intro d i u t _ F w
  obtain ⟨z,a,b,c,k⟩ := w.laws.lifts 1
  exact ⟨z,a,b,c,k,InImage.cyclic s 1 k⟩

end Onsiteability
