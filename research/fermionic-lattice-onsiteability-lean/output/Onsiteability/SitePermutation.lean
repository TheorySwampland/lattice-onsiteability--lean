import Onsiteability.Rim

/-! # Permutation of complete site factors, including the odd generators -/

noncomputable section
namespace Onsiteability
open Cut

def Permutes (A : Finset Site) (t : Site → Region) (u : U) (σ : Equiv.Perm (↥A)) : Prop :=
  ∀ x : ↥A, image u (localAlg (t x.val)) = localAlg (t (σ x).val)

namespace Permutes
variable {A : Finset Site} {t : Site → Region} {u v : U} {σ τ : Equiv.Perm (↥A)}

theorem identity (A : Finset Site) (t : Site → Region) : Permutes A t 1 1 := by
  intro x
  exact image_fixed fun X _ ↦ conjugate_one X

theorem mul (a : Permutes A t u σ) (b : Permutes A t v τ) : Permutes A t (u*v) (σ*τ) := by
  intro x
  rw [image_mul,b,a]
  rfl

theorem cancel (σ : Equiv.Perm (↥A)) (x : ↥A) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

theorem inverse (a : Permutes A t u σ) : Permutes A t u⁻¹ σ⁻¹ := by
  intro x
  have h := a (σ⁻¹ x)
  rw [cancel] at h
  rw [← h,image_inverse]

theorem carries (a : Permutes A t u σ) (x : ↥A) :
    Carries u (t x.val) (t (σ x).val) := by
  intro X hx
  rw [← a x]
  exact mem_image.mpr ⟨X,hx,rfl⟩

theorem into (a : Permutes A t u σ) {S T : Finset Site} (s : S ⊆ A)
    (h : ∀ x : ↥A, x.val ∈ S → (σ x).val ∈ T) : Carries u (S.sup t) (T.sup t) := by
  have c (i : Site) (hi : i ∈ S) : Carries u (t i) (T.sup t) :=
    let x : ↥A := ⟨i,s hi⟩
    fun X hx ↦ localAlg_mono (Finset.le_sup (h x hi)) (a.carries x X hx)
  exact fun X hx ↦ localAlg_mono (Finset.sup_le (fun _ _ ↦ le_rfl))
    (Carries.aggregate (t := fun _ ↦ T.sup t) c X hx)

theorem maps (a : Permutes A t u σ) {S T : Finset Site} (s : S ⊆ A) (b : T ⊆ A)
    (h : ∀ x : ↥A, x.val ∈ S ↔ (σ x).val ∈ T) :
    image u (localAlg (S.sup t)) = localAlg (T.sup t) := by
  refine le_antisymm (image_le (a.into s (fun x ↦ (h x).mp))) (le_image (a.inverse.into b ?_))
  intro x hx
  exact (h _).mpr (by rwa [cancel])

theorem spreads (a : Permutes A t u σ) (g : Geometric t) {j : ℕ}
    (h : ∀ x : ↥A, close j x.val (σ x).val) : Spreads t A j u := by
  intro i hi X hx
  let x : ↥A := ⟨i,hi⟩
  have m := g (σ x).val
  refine ⟨t (σ x).val,⟨?_,?_⟩,a.carries x _ hx⟩
  · exact fun y hy ↦ (m.1 y hy).symm ▸ h x
  · exact fun y hy ↦ (m.2 y hy).symm ▸ h x

theorem propagation (a : Permutes A t u σ) (g : Geometric t) (v : LocalEven (A.sup t) u)
    {j : ℕ} (h : ∀ x : ↥A, close j x.val (σ x).val) : Bidirectional t A j u := by
  refine ⟨v,a.spreads g h,a.inverse.spreads g (fun x ↦ close_rev ?_)⟩
  simpa only [cancel] using h (σ⁻¹ x)

end Permutes
end Onsiteability
