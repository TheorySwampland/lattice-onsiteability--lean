import Onsiteability.BosonSwap
import Onsiteability.DiskTensor

/-!
# Simultaneous local changes of finite-register coordinates

An involutive even change of coordinates transports finite regions by
conjugation. Disjoint swaps can be combined before treating any gates,
projections, or representation laws.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

/-- The full algebra on R is sent into that on S. -/
def Carries (w : U) (R S : Region) : Prop := ∀ X ∈ localAlg R, conjugate w X ∈ localAlg S

namespace Carries

variable {w v : U} {R T S H : Region}

theorem fixed (h : ∀ X ∈ localAlg R, conjugate w X = X) : Carries w R R :=
  fun X hx ↦ (h X hx).symm ▸ hx

theorem sup (h : Carries w R S) (k : Carries w T H) :
    Carries w (R ⊔ T) (S ⊔ H) := by
  intro X hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases from_union hx with hx | hx
    · exact localAlg_mono le_sup_left (h x hx)
    · exact localAlg_mono le_sup_right (k x hx)
  | algebraMap z =>
    rw [show conjugate w (algebraMap ℂ Op z) = _ from (conjugate w).toAlgEquiv.commutes z]
    exact (localAlg _).algebraMap_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | star _ _ ha => rw [map_star]; exact star_mem ha

theorem bottom (w : U) : Carries w ⊥ ⊥ := by
  apply fixed
  intro X hx
  have h : localAlg ⊥ ≤ (⊥ : StarSubalgebra ℂ Op) := StarAlgebra.adjoin_le (by simp [generator])
  obtain ⟨z,rfl⟩ := StarSubalgebra.mem_bot.mp (h hx)
  exact (conjugate w).toAlgEquiv.commutes _

theorem aggregate {A : Finset Site} {n t : Site → Region} (h : ∀ i ∈ A, Carries w (n i) (t i)) :
    Carries w (A.sup n) (A.sup t) := by
  induction A using Finset.induction_on with
  | empty => exact bottom _
  | @insert i a _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self ..)).sup (ih fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi))

theorem ignore_right (h : Carries w R S) (hv : LocalEven T v) (hd : Disjoint T R) :
    Carries (w*v) R S := by
  intro X hx
  rw [conjugate_mul,hv.fixes (Prod.disjoint_iff.mp hd) hx]
  exact h _ hx

end Carries

theorem exchange_boson {R S : Region} (hr : R.1 = ∅) (hs : S.1 = ∅)
    (hd : Disjoint R S) (he : states R = states S) :
    ∃ w : U, LocalEven (R ⊔ S) w ∧ w*w = 1 ∧ Carries w R S ∧ Carries w S R := by
  let p : Chart R (Label R) := ⟨Equiv.refl _⟩
  let q : Chart S (Label R) := ⟨Fintype.equivOfCardEq he⟩
  refine ⟨p.swap q hr hd,p.swap_local q hr hs hd,p.swap_square q hr hd,
    fun _ hx ↦ p.swap_into q hr hd hx,?_⟩
  rw [p.swap_flip q hr hs hd]
  exact fun _ hx ↦ q.swap_into p hs hd.symm hx

theorem exchange_all {A : Finset Site} {n t : Site → Region}
    (hj : Separated (n ⊔ t)) (h : ∀ i ∈ A, ∃ w : U, LocalEven (n i ⊔ t i) w ∧
      w*w = 1 ∧ Carries w (n i) (t i) ∧ Carries w (t i) (n i)) :
    ∃ w : U, LocalEven (A.sup (n ⊔ t)) w ∧ w*w = 1 ∧
      ∀ i ∈ A, Carries w (n i) (t i) ∧ Carries w (t i) (n i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,LocalEven.one _,one_mul _,by simp⟩
  | @insert i a hi ih =>
    obtain ⟨w,hw,hww,hw₁,hw₂⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨v,hv,hvv,ht⟩ := ih (fun _ hm ↦ h _ (Finset.mem_insert_of_mem hm))
    have hd : Disjoint (n i ⊔ t i) (a.sup (n ⊔ t)) :=
      Finset.disjoint_sup_right.mpr fun j hj' ↦ hj i j (fun e ↦ hi (e.symm ▸ hj'))
    have hc := hw.commute hv (Prod.disjoint_iff.mp hd)
    rw [Finset.sup_insert]
    refine ⟨w*v,(hw.mono le_sup_left).mul (hv.mono le_sup_right),
      by rw [interchange hc.symm,hww,hvv,mul_one],fun j hj' ↦ ?_⟩
    rcases Finset.mem_insert.mp hj' with rfl | hm
    · exact ⟨hw₁.ignore_right hv (hd.symm.mono_right le_sup_left),
        hw₂.ignore_right hv (hd.symm.mono_right le_sup_right)⟩
    · have hs : Disjoint (n i ⊔ t i) (n j ⊔ t j) := hd.mono_right (Finset.le_sup (f := n ⊔ t) hm)
      rw [hc.eq]
      exact ⟨(ht j hm).1.ignore_right hw (hs.mono_right le_sup_left),
        (ht j hm).2.ignore_right hw (hs.mono_right le_sup_right)⟩

end Onsiteability
