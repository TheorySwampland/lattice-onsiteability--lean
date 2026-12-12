import Onsiteability.MajoranaRotation
import Onsiteability.SitePermutation

/-! # Signed transport on one Majorana axis and exact fixation of the other -/

noncomputable section
namespace Onsiteability.Majorana
open Cut

def Signed (u : U) (X Y : Op) := conjugate u X = Y ∨ conjugate u X = -Y

variable {u v : U} {X Y Z : Op} {x y z : Address} {R : Region}

theorem Signed.inverse (h : Signed u X Y) : Signed u⁻¹ Y X := by
  have m : conjugate u⁻¹ (conjugate u X) = X := by rw [← conjugate_mul,inv_mul_cancel,conjugate_one]
  rcases h with h|h
  · left
    rwa [h] at m
  · right
    rw [h,map_neg] at m
    exact neg_eq_iff_eq_neg.mp m

theorem Signed.after (h : Signed u Y Z) (k : Signed v X Y) : Signed (u*v) X Z := by
  unfold Signed
  rw [conjugate_mul]
  rcases k with k|k <;> rcases h with h|h <;> simp only [k,map_neg,h,neg_neg,or_true,true_or]

theorem Signed.mem (h : Signed u X Y) (hy : Y ∈ localAlg R) : conjugate u X ∈ localAlg R := by
  rcases h with h|h
  · rwa [h]
  · rw [h]
    exact neg_mem hy

theorem carries_port (a : conjugate u (first x) ∈ localAlg R)
    (b : conjugate u (second x) ∈ localAlg R) : Carries u (port x) R := by
  have v : conjugate u (create x) ∈ localAlg R := by
    have h := (localAlg R).smul_mem (add_mem a ((localAlg R).smul_mem b Complex.I)) ((2:ℂ)⁻¹)
    rw [← map_smul,← map_add,generate,map_smul,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at h
    exact h
  have sub : localAlg (port x) ≤ (localAlg R).comap (conjugate u).toStarAlgHom := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ (⟨i,hi,rfl⟩|⟨i,hi,_⟩)
    · rw [Finset.mem_singleton.mp hi]
      exact v
    · exact False.elim (Finset.notMem_empty i hi)
  exact fun _ h ↦ sub h

theorem image_port (a : Signed u (first x) (first y)) (b : Signed u (second x) (second y)) :
    image u (localAlg (port x)) = localAlg (port y) :=
  le_antisymm (image_le (carries_port (a.mem (first_mem _)) (b.mem (second_mem _))))
    (le_image (carries_port (a.inverse.mem (first_mem _)) (b.inverse.mem (second_mem _))))

def sites (f : Site → Address) (i : Site) := port (f i)

theorem geometric {f : Site → Address} (h : ∀ i, (f i).1 = i) : Geometric (sites f) := by
  intro i
  simp [sites,port,Located,h]

def Shifts (A : Finset Site) (f : Site → Address) (u : U) (σ : Equiv.Perm (↥A)) :=
  ∀ i : ↥A, Signed u (first (f i.val)) (first (f (σ i).val)) ∧
    conjugate u (second (f i.val)) = second (f i.val)

variable {A : Finset Site} {f : Site → Address} {σ τ : Equiv.Perm (↥A)}

theorem Shifts.mul (h : Shifts A f u σ) (k : Shifts A f v τ) : Shifts A f (u*v) (σ*τ) := by
  intro i
  exact ⟨(h (τ i)).1.after (k i).1,by rw [conjugate_mul,(k i).2,(h i).2]⟩

theorem Shifts.inverse (h : Shifts A f u σ) : Shifts A f u⁻¹ σ⁻¹ := by
  intro i
  have q := (h (σ⁻¹ i)).1.inverse
  rw [Permutes.cancel] at q
  exact ⟨q,by
    conv_lhs => rhs; rw [← (h i).2]
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one]⟩

end Onsiteability.Majorana
