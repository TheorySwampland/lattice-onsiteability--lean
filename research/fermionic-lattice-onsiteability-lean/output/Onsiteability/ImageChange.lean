import Onsiteability.FixedImage
import Onsiteability.CyclicScalar

/-!
# The image test is independent of the spatial lifts and the background

The two constant corrections may be different. Only free label
independence of the original scalar model is used via the already
constructed onsite padding in fixed_image_sufficient.
-/

noncomputable section
namespace Onsiteability
open Density

variable {G B L : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {k k' : B → B → B → B → Angle}

theorem InImage.add_boundary (h : InImage s k) (t : B → B → B → Angle)
    (ht : ∀ g b c d, k' g b c d = k g b c d + d₃ Density.trivial t g b c d) :
    InImage s k' := by
  obtain ⟨χ,hχ,u,hu⟩ := h
  refine ⟨χ,hχ,fun g b c ↦ u g b c + t g b c,fun g b c d ↦ ?_⟩
  rw [ht,d₃_add,← hu]
  abel

theorem InImage.of_boundary (s : Section e)
    (h : ∃ u, ∀ g b c d, k g b c d = d₃ Density.trivial u g b c d) : InImage s k := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun _ _ ↦ 1,fun _ _ _ ↦ rfl,u,fun g b c d ↦ ?_⟩
  simp [OddEndpoint.correction,hu]

section Lifts
variable [MulAction B L] {a : B → Density.Rule L Angle}
  {z z' : B → Angle} {p q p' q' : B → B → Density.Rule L Angle}
  {c c' : B → B → B → Density.Rule L Angle}

theorem Density.Lifts.class_change (h : Lifts (recenter a z) p q c)
    (h' : Lifts (recenter a z') p' q' c') (o o' : L) :
    ∃ t, ∀ g b i j, strong o' c' g b i j = strong o c g b i j + d₃ Density.trivial t g b i j := by
  obtain ⟨v,t,ht⟩ := h.change o (h.correction o h')
  have he : (fun i j l ↦ c' i j l - c i j l) =
      fun i j l ↦ d₂ pull v i j l + const L (t i j l) :=
    funext fun i ↦ funext fun j ↦ funext (ht i j)
  refine ⟨t,fun g b i j ↦ ?_⟩
  have hd := congrArg (fun t ↦ d₃ pull t g b i j) he
  rw [d₃_sub,d₃_add,d₃_d₂ pull mul_pull,zero_add,d₃_const,h.constant o,h'.constant o'] at hd
  have hx := congrArg (evaluate (fun _ ↦ o)) hd
  rw [map_sub,evaluate_const,evaluate_const,evaluate_const] at hx
  exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)

theorem image_independent (s : Section e) (h : Lifts (recenter a z) p q c)
    (h' : Lifts (recenter a z') p' q' c') (o o' : L) :
    InImage s (strong o c) ↔ InImage s (strong o' c') := by
  obtain ⟨t,ht⟩ := h.class_change h' o o'
  obtain ⟨u,hu⟩ := h'.class_change h o' o
  exact ⟨fun h ↦ h.add_boundary t ht,fun h ↦ h.add_boundary u hu⟩

/-- With all product labels available, a cyclic quotient requires no
additional strong-class test or given free coordinate. -/
theorem cyclic_full_onsite [Finite B] [IsCyclic B] (he : Central e)
    {F : Family G} (hF : Admissible e F) (hs : FullScalar e F a) (o : L) :
    StablyOnsite e F := by
  classical
  let _ := Fintype.ofFinite B
  obtain ⟨t⟩ := section_exists e
  refine full_image_sufficient t he hF hs o (fun z p q c hl ↦ InImage.of_boundary _ ?_)
  exact Density.Cyclic.primitive₄ (angle_divisible _ Fintype.card_pos) _ (hl.cocycle o)

end Lifts
end Onsiteability
