import Onsiteability.CornerSplit

/-! # Two exchanged matrix blocks -/

noncomputable section
namespace Onsiteability.Corner
open CStarAlgebra

variable {A : Type} [CStarAlgebra A] (g : A ≃⋆ₐ[ℂ] A) {z : A}

theorem component (hz : IsMinCentralStarProj z) (ho : z * g z = 0) (x y : Block hz) :
    project hz (x.val + g y.val) = x := by
  have hm := congrArg g (show z * y.val = y.val from y.property)
  rw [map_mul] at hm
  have e : z * g y.val = 0 := by
    calc
      _ = z * (g z * g y.val) := by rw [hm]
      _ = 0 := by rw [← mul_assoc,ho,zero_mul]
  apply Subtype.ext
  change z * (x.val + g y.val) = x.val
  rw [mul_add,show z * x.val = x.val from x.property,e,add_zero]

def exchanged (hg : Function.Involutive g) (hz : IsMinCentralStarProj z)
    (ho : z * g z = 0) (ht : z + g z = 1) : A ≃⋆ₐ[ℂ] (Block hz × Block hz) where
  toFun x := (project hz x,project hz (g x))
  invFun y := y.1.val + g y.2.val
  left_inv x := by
    change z*x + g (z*g x) = x
    rw [map_mul,hg,← add_mul,ht,one_mul]
  right_inv y := by
    refine Prod.ext (component g hz ho y.1 y.2) ?_
    change project hz (g (y.1.val + g y.2.val)) = y.2
    rw [map_add,hg,add_comm]
    exact component g hz ho y.2 y.1
  map_add' x y := by
    rw [map_add]
    exact Prod.ext (Subtype.ext (mul_add z x y)) (Subtype.ext (mul_add z (g x) (g y)))
  map_smul' a x := by
    rw [map_smul]
    exact Prod.ext (Subtype.ext (mul_smul_comm a z x))
      (Subtype.ext (mul_smul_comm a z (g x)))
  map_mul' x y := by
    rw [map_mul]
    exact Prod.ext (project_mul hz x y) (project_mul hz (g x) (g y))
  map_star' x := by
    rw [map_star]
    exact Prod.ext (project_star hz x) (project_star hz (g x))

theorem swap (hg : Function.Involutive g) (hz : IsMinCentralStarProj z)
    (ho : z * g z = 0) (ht : z + g z = 1) (x : A) :
    exchanged g hg hz ho ht (g x) = (exchanged g hg hz ho ht x).swap := by
  change (project hz (g x),project hz (g (g x))) = (project hz (g x),project hz x)
  rw [hg]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def pairMap {B : Type} [CStarAlgebra B] {n : ℕ} (f : B ≃⋆ₐ[ℂ] Mat n) :
    (B × B) ≃⋆ₐ[ℂ] (Mat n × Mat n) where
  toFun x := (f x.1,f x.2)
  invFun y := (f.symm y.1,f.symm y.2)
  left_inv _ := Prod.ext (f.symm_apply_apply _) (f.symm_apply_apply _)
  right_inv _ := Prod.ext (f.apply_symm_apply _) (f.apply_symm_apply _)
  map_add' _ _ := Prod.ext (map_add f _ _) (map_add f _ _)
  map_smul' _ _ := Prod.ext (map_smul f _ _) (map_smul f _ _)
  map_mul' _ _ := Prod.ext (map_mul f _ _) (map_mul f _ _)
  map_star' _ := Prod.ext (map_star f _) (map_star f _)

/-- The grading in the two-block case is literally the transposition. -/
theorem classify [FiniteDimensional ℂ A] [Nontrivial A] (hg : Function.Involutive g)
    (hi : Indecomposable g) :
    ∃ n : ℕ, NeZero n ∧ (Nonempty (A ≃⋆ₐ[ℂ] Mat n) ∨
      ∃ f : A ≃⋆ₐ[ℂ] (Mat n × Mat n), ∀ x, f (g x) = (f x).swap) := by
  obtain ⟨k,hk,z,hz,_⟩ := exists_minCentralStarProj_partition (A := A)
  have hz₀ := hz 0
  let _ : IsSimpleRing (Block hz₀) := isSimpleRing_centralCorner_of_min hz₀
  obtain ⟨n,hn,⟨f⟩⟩ := exists_starAlgEquiv_matrix_of_isSimpleRing (A := Block hz₀)
  refine ⟨n,hn,?_⟩
  rcases orbit g hg hi hz₀ with h | ⟨ho,ht⟩
  · exact Or.inl ⟨(whole hz₀ h).trans f⟩
  · refine Or.inr ⟨(exchanged g hg hz₀ ho ht).trans (pairMap f),fun x ↦ ?_⟩
    exact congrArg (pairMap f) (swap g hg hz₀ ho ht x)

end Onsiteability.Corner
