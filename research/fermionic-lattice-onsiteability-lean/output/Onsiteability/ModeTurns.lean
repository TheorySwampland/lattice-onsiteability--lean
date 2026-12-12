import Onsiteability.HalfPermutation

/-! # Simultaneous site rotations and the complementary Majorana shift -/

noncomputable section
namespace Onsiteability
open Cut

theorem local_product_action {t : Site → Region} (g : Geometric t) (A : Finset Site)
    (v : Site → U) (h : ∀ x, LocalEven (t x) (v x)) :
    ∃ p : U, LocalEven (A.sup t) p ∧
      ∀ x ∈ A, ∀ X ∈ localAlg (t x), conjugate p X = conjugate (v x) X := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,LocalEven.one _,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨u,l,e⟩ := ih
    have d : Disjoint (t i) (A.sup t) :=
      Finset.disjoint_sup_right.mpr fun y hy ↦ g.separated i y (fun z ↦ hi (z.symm ▸ hy))
    rw [Finset.sup_insert]
    refine ⟨v i * u,((h i).mono le_sup_left).mul (l.mono le_sup_right),fun x hx X hX ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|r
    · rw [conjugate_mul,l.fixes (Prod.disjoint_iff.mp d.symm) hX]
    · rw [((h i).commute l (Prod.disjoint_iff.mp d)).eq,conjugate_mul,
        (h i).fixes (Prod.disjoint_iff.mp (d.mono_right (Finset.le_sup r))) hX,e _ r _ hX]

namespace Majorana
variable {A : Finset Site} {f : Site → Address} {σ : Equiv.Perm (↥A)} {u p : U}

def Turns (A : Finset Site) (f : Site → Address) (p : U) : Prop :=
  ∀ x ∈ A, conjugate p (first (f x)) = second (f x) ∧
    conjugate p (second (f x)) = -first (f x)

theorem turns (A : Finset Site) (hf : ∀ i, (f i).1 = i) :
    ∃ p : U, LocalEven (A.sup (sites f)) p ∧ Permutes A (sites f) p 1 ∧ Turns A f p := by
  obtain ⟨p,l,e⟩ := local_product_action (geometric hf) A (fun i ↦ turn (f i)) (fun _ ↦ turn_local _)
  refine ⟨p,l,?_,fun x hx ↦ ?_⟩
  · intro x
    have h := e _ x.property
    have eq : image p (localAlg (sites f x.val)) = image (turn (f x.val)) (localAlg (sites f x.val)) := by
      ext X
      rw [mem_image,mem_image]
      exact exists_congr fun Y ↦ and_congr_right fun hy ↦ by rw [h _ hy]
    exact eq.trans (image_inner (turn_local _).1)
  · exact ⟨(e _ hx _ (first_mem _)).trans (turn_first _),
      (e _ hx _ (second_mem _)).trans (turn_second _)⟩

theorem Turns.combined (v : Turns A f p) (h : Shifts A f u σ) :
    Permutes A (sites f) (u * act p u) σ := by
  intro i
  obtain ⟨a,b⟩ := v _ i.property
  have inv₁ : conjugate p⁻¹ (first (f i.val)) = -second (f i.val) :=
    neg_eq_iff_eq_neg.mp (by
      rw [← map_neg,← b,← conjugate_mul,inv_mul_cancel,conjugate_one])
  have inv₂ : conjugate p⁻¹ (second (f i.val)) = first (f i.val) := by
    rw [← a,← conjugate_mul,inv_mul_cancel,conjugate_one]
  apply image_port
  · unfold Signed
    simp only [act,conjugate_mul,inv₁,map_neg,(h i).2,b,neg_neg]
    exact (h i).1
  · have e := (v _ (σ i).property).1
    have t := (h (σ i)).2
    unfold Signed
    simp only [act,conjugate_mul,inv₂]
    rcases (h i).1 with d|d <;> simp only [d,map_neg,e,t,true_or,or_true]

end Majorana
end Onsiteability
