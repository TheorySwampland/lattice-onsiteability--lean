import Onsiteability.ScalarArc

/-! # Cancel interior translates before scheduling the scalar gates -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L] {d : ℕ}

def plus (M : Finset Point) (p : Point) := M.image (fun i ↦ i+p) \ M
def minus (M : Finset Point) (p : Point) := M \ M.image (fun i ↦ i+p)

theorem plus_iff {M : Finset Point} {p i : Point} :
    i ∈ plus M p ↔ i-p ∈ M ∧ i ∉ M := by
  rw [plus,Finset.mem_sdiff,Finset.mem_image]
  exact and_congr_left fun _ ↦ ⟨fun ⟨x,h,e⟩ ↦ by rw [← e,add_sub_cancel_right]; exact h,
    fun h ↦ ⟨_,h,sub_add_cancel ..⟩⟩

theorem minus_iff {M : Finset Point} {p i : Point} :
    i ∈ minus M p ↔ i ∈ M ∧ i-p ∉ M := by
  rw [minus,Finset.mem_sdiff,Finset.mem_image]
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun ⟨x,h,e⟩ ↦ by rw [← e,add_sub_cancel_right]; exact h,fun h ↦ ⟨_,h,sub_add_cancel ..⟩⟩

def rim (M : Finset Point) (I : Mask) (p : Point) (a : Point → A) :=
  (∑ i ∈ (plus M p).filter (fun j ↦ I j), a i) - ∑ i ∈ (minus M p).filter (fun j ↦ I j), a i

theorem rim_eq (M : Finset Point) (I : Mask) (p : Point) (a : Point → A) :
    rim M I p a = ∑ i ∈ M, (clip I a (i+p) - clip I a i) := by
  rw [rim,Finset.sum_filter,Finset.sum_filter,plus,minus,Finset.sum_sdiff_sub_sum_sdiff,
    Finset.sum_image (fun _ _ _ _ ↦ add_right_cancel),Finset.sum_sub_distrib]
  rfl

theorem flux_rim (M : Finset Point) (I : Mask) (a b : Point → A) :
    flux M I (a,b) = rim M I ex a + rim M I ey b := by
  rw [rim_eq,rim_eq,← Finset.sum_add_distrib]
  change (∑ i ∈ M, boundary (clip I a) (clip I b) i) = _
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [boundary,diff,diff]; abel

theorem rim_split (M : Finset Point) (I J K : Mask)
    (h : ∀ i, I i = (J i || K i)) (d : ∀ i, J i = true → K i = false)
    (p : Point) (a : Point → A) : rim M I p a = rim M J p a + rim M K p a := by
  rw [rim_eq,rim_eq,rim_eq,← Finset.sum_add_distrib]
  have e (i) : clip I a i = clip J a i + clip K a i := by
    by_cases y : J i = true
    · simp [clip,keep,h i,y,d _ y]
    simp [clip,keep,h i,y]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e,e]; abel

end Onsiteability.Plaquette
