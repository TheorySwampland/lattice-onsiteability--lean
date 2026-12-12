import Onsiteability.VertexBox

/-!
# Cover of the grid strip after the edge cancellation

Interior coordinates use the adjacent open edge. Points outside both
coordinate intervals are placed at the appropriate one of four corners.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {n N a b : ℕ} {i : Grid N} {x : Site}

theorem corner_cover (ha : a ≤ n) (hx : x ∈ square n)
    (h₁ : ¬ (-(n:ℤ)+a ≤ x.1 ∧ x.1 < (n:ℤ)-a))
    (h₂ : ¬ (-2*(n:ℤ)+a ≤ x.2 ∧ x.2 < -(a:ℤ))) :
    placeAt n i x ∈ vertices n N a := by
  rw [mem_square] at hx
  have first : ∃ (l : Grid N) (y : Site), placeAt n i x = placeAt n l y ∧ y.2 = x.2 ∧
      (n:ℤ)-a ≤ y.1 ∧ y.1 < (n:ℤ)+a := by
    by_cases h : (n:ℤ)-a ≤ x.1
    · exact ⟨i,x,rfl,rfl,h,by omega⟩
    obtain ⟨l,rfl⟩ := Side.right.prev i
    refine ⟨l,_,(Side.right.next_place l n x).symm,?_⟩
    simp only [Prod.fst_add,Prod.snd_add,Side.axis,shift,mul_one,mul_zero,Nat.cast_mul,
      Nat.cast_ofNat]
    omega
  obtain ⟨l,y,e,t,lo,hi⟩ := first
  rw [e]
  by_cases h : -(a:ℤ) ≤ y.2
  · exact corner_in l (corner_of_offset ha ⟨lo,hi,h,by omega⟩)
  obtain ⟨k,rfl⟩ := Side.top.prev l
  rw [← Side.top.next_place]
  apply corner_in k
  apply corner_of_offset ha
  simp only [Prod.fst_add,Prod.snd_add,Side.axis,shift,mul_one,mul_zero,Nat.cast_mul,
    Nat.cast_ofNat]
  omega

theorem strip_cover (hb : b ≤ a) (ha : a ≤ n) (hx : x ∈ strip n N b) :
    x ∈ vertices n N a ∨ ∃ (d : Side) (l : Grid N), x ∈ d.middle n b a l := by
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨mz,w⟩ := Finset.mem_sdiff.mp m
  rw [mem_inset] at w
  have u := mem_square.mp mz
  by_cases p : -(n:ℤ)+a ≤ z.1 ∧ z.1 < (n:ℤ)-a
  · right
    by_cases q : -(b:ℤ) ≤ z.2
    · exact ⟨.top,i,Finset.mem_image_of_mem _ (by
        simp only [Side.rect,Finset.mem_product,Finset.mem_Ico]; omega)⟩
    obtain ⟨l,rfl⟩ := Side.top.prev i
    refine ⟨.top,l,Finset.mem_image.mpr ⟨_,?_,Side.top.next_place l n z⟩⟩
    simp only [Side.rect,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,Prod.snd_add,
      Side.axis,shift,mul_one,mul_zero,Nat.cast_mul,Nat.cast_ofNat]
    omega
  by_cases t : -2*(n:ℤ)+a ≤ z.2 ∧ z.2 < -(a:ℤ)
  · right
    by_cases q : (n:ℤ)-b ≤ z.1
    · exact ⟨.right,i,Finset.mem_image_of_mem _ (by
        simp only [Side.rect,Finset.mem_product,Finset.mem_Ico]; omega)⟩
    obtain ⟨l,rfl⟩ := Side.right.prev i
    refine ⟨.right,l,Finset.mem_image.mpr ⟨_,?_,Side.right.next_place l n z⟩⟩
    simp only [Side.rect,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,Prod.snd_add,
      Side.axis,shift,mul_one,mul_zero,Nat.cast_mul,Nat.cast_ofNat]
    omega
  exact Or.inl (corner_cover ha mz p t)

theorem strip_to_vertices {t : Site → Region} {u : U} (hb : b ≤ a) (ha : a ≤ n)
    (k : LocalEven ((strip n N b).sup t) u)
    (h : ∀ (d : Side) (i : Grid N), ∀ X ∈ localAlg ((d.middle n b a i).sup t), conjugate u X = X) :
    LocalEven ((vertices n N a).sup t) u := by
  let C := strip n N b \ vertices n N a
  have e : strip n N b ⊆ vertices n N a ∪ C :=
    fun _ hx ↦ Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun y ↦ Finset.mem_sdiff.mpr ⟨hx,y⟩)
  have agree : Cut.AgreesOn u 1 (C.sup t) := by
    refine Cut.AgreesOn.aggregate fun x hx X hX ↦ ?_
    obtain ⟨m,y⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨d,i,r⟩ := (strip_cover hb ha m).resolve_left y
    rw [h d i _ (localAlg_mono (Finset.le_sup r) hX),conjugate_one]
  exact k.trim (S := C.sup t) (by rw [← Finset.sup_union]; exact Finset.sup_mono e)
    (fun X hx ↦ (agree X hx).trans (conjugate_one X))

end Onsiteability.Face
