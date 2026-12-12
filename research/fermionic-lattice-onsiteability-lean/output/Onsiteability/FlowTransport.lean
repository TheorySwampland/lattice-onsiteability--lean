import Onsiteability.RegionTransport

/-!
# Transfer the actual cut algebra and its dimension ratio

Arc coordinates can be retained as local coordinates on the translated
frame. The four local algebras are carried by one and the same operator.
-/

noncomputable section
namespace Onsiteability

variable {w u : U} {R S T H : Region}

theorem Reindexes.image_eq (h : Reindexes w R S) :
    Cut.image w (localAlg R) = localAlg S :=
  le_antisymm (Cut.image_le h.2.1) (Cut.le_image h.2.2.1)

theorem Reindexes.carries (h : Reindexes w R S) (l : Reindexes w T H) (t : Carries u R T) :
    Carries (act w u) S H := by
  intro X hx
  rw [conjugate_act]
  exact l.2.1 _ (t _ (h.2.2.1 _ hx))

namespace Cut

theorem image_inf (w : U) (C D : Algebra) : image w (C ⊓ D) = image w C ⊓ image w D := by
  ext X
  change X ∈ image w (C ⊓ D) ↔ X ∈ image w C ∧ X ∈ image w D
  rw [mem_image_iff,mem_image_iff,mem_image_iff]
  rfl

theorem ratio_transport {L I O V A B C D : Region} (l : Reindexes w L A) (i : Reindexes w I B)
    (o : Reindexes w O C) (v : Reindexes w V D) (u : U) :
    ratio (act w u) A B C D = ratio u L I O V := by
  have e : image w (edge u L I O) = edge (act w u) A B C := by
    rw [edge,support,image_inf,image_sup,i.image_eq,o.image_eq,edge,support,← l.image_eq,
      act,image_mul,image_inverse,image_mul]
  have dim := image_dimension w (localAlg V)
  rw [v.image_eq,local_finrank,local_finrank] at dim
  rw [ratio,ratio,← e,image_dimension,← Nat.cast_pow,← Nat.cast_pow,dim]

end Cut

namespace CircleNet
variable {s z : CircleNet} {k : ℝ} {a : ℚ}

theorem Reads.transport (h : s.Reads u k a) (l : Reindexes w s.whole z.whole)
    (c : ∀ x y, Reindexes w (s.arc x y) (z.arc x y)) : z.Reads (act w u) k a := by
  have m := l.maps h.1
  refine ⟨m,⟨Cut.preserves_even m.2,fun x y b ↦ (c x y).carries (c _ _) (h.2.1.forward x y b),
    ?_⟩,fun x ↦ ?_⟩
  · rw [show (act w u)⁻¹ = act w u⁻¹ by simp [act,mul_assoc]]
    exact fun x y b ↦ (c x y).carries (c _ _) (h.2.1.backward x y b)
  exact (Cut.ratio_transport (c (x-2*k) x) (c (x-k) (x+k))
    (c (x-3*k) (x-k)) (c (x-k) x) u).trans (h.2.2 x)

end CircleNet
end Onsiteability
