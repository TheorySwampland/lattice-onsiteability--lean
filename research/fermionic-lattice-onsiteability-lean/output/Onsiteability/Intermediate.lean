import Onsiteability.TraceProjection

/-!
# Intermediate graded algebras and their exact support

In an internal product A B, adjoining the whole exterior B to a graded
algebra M isolates the smallest interior algebra needed to generate M.
The formula uses intersection inside the actual ambient algebra.
-/

noncomputable section
namespace Onsiteability.Cut

variable {A B C D : Algebra} {R : Region} {X Y P : Op}

theorem product_span (h : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs : Supercommute A B) : space (localAlg R) = space A * space B :=
  (congrArg space h.symm).trans (product_eq_sup (ordered (le_sup_right.trans h.le) ha hb hs)).symm

theorem product_separate (h : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs : Supercommute A B) (hx : X ∈ localAlg R) (hy : Y ∈ localAlg R)
    (he : ∀ a ∈ A, ∀ b ∈ B, normalizedTrace R (a*b*X) = normalizedTrace R (a*b*Y)) :
    X = Y := by
  apply separate le_rfl hx hy
  intro Z hz
  have hz' : Z ∈ space A * space B := product_span h ha hb hs ▸
    (show Z ∈ space (localAlg R) from hz)
  refine Submodule.mul_induction_on hz' he (fun U V hu hv ↦ ?_)
  rw [add_mul,add_mul,normalizedTrace_add,normalizedTrace_add,hu,hv]

theorem Projects.replace (hp : Projects R C X P) (c : C ≤ localAlg R)
    (hx : X ∈ localAlg R) {a b : Op} (ha : a ∈ C) (hb : b ∈ C) :
    normalizedTrace R (X*a*b) = normalizedTrace R (P*a*b) := by
  rw [mul_assoc,mul_assoc,normalizedTrace_mul_comm hx (c (mul_mem ha hb)),
    normalizedTrace_mul_comm (c hp.1) (c (mul_mem ha hb)),hp.2 _ (mul_mem ha hb)]

/-- Any intermediate graded algebra containing B is determined by its part in A. -/
theorem intermediate (h : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs : Supercommute A B) (bc : B ≤ C) (c : C ≤ localAlg R) (hc : Graded C) :
    (C ⊓ A) ⊔ B = C := by
  let N := (C ⊓ A) ⊔ B
  have nc : N ≤ C := sup_le inf_le_left bc
  have ar : A ≤ localAlg R := le_sup_left.trans h.le
  refine le_antisymm nc (fun X hx ↦ ?_)
  obtain ⟨P,hp⟩ := projection (nc.trans c) X
  have he : X = P := by
    apply product_separate h ha hb hs (c hx) (c (nc hp.1))
    intro a x b y
    obtain ⟨Q,hq⟩ := projection c a
    have q : Q ∈ C ⊓ A := hq.into_factor c hc h ha hb hs bc x
    have t : Q*b ∈ N :=
      mul_mem ((show C ⊓ A ≤ N from le_sup_left) q) ((show B ≤ N from le_sup_right) y)
    rw [hq.replace c (ar x) (bc y) hx,hq.replace c (ar x) (bc y) (nc hp.1),hp.2 _ t]
  exact he.symm ▸ hp.1

/-- The projection of a finite sum of ordered products in D B onto A lies in D. -/
theorem projects_product (h : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs : Supercommute A B) (da : D ≤ A) (hx : X ∈ space D * space B) :
    ∃ P ∈ D, Projects R A X P := by
  refine Submodule.mul_induction_on hx (fun a x b y ↦ ?_) (fun U V hu hv ↦ ?_)
  · have p : normalizedTrace R b • a ∈ D := D.smul_mem x _
    refine ⟨_,p,da p,fun Z hz ↦ ?_⟩
    rw [mul_smul_comm,normalizedTrace_smul,← mul_assoc,
      factor h ha hb hs (mul_mem hz (da x)) y,mul_comm]
  · obtain ⟨P,hp,h⟩ := hu
    obtain ⟨Q,hq,h'⟩ := hv
    exact ⟨P+Q,add_mem hp hq,h.add h'⟩

theorem intersection (h : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs : Supercommute A B) (da : D ≤ A) (hd : Graded D) :
    (D ⊔ B) ⊓ A = D := by
  refine le_antisymm (fun X hx ↦ ?_) (le_inf le_sup_left da)
  have hx' : X ∈ space D * space B := by
    rw [product_eq_sup (ordered (le_sup_right.trans h.le) hd hb (hs.mono da le_rfl))]
    exact hx.1
  obtain ⟨P,hp,hp'⟩ := projects_product h ha hb hs da hx'
  have e := hp'.unique (Projects.self R hx.2) (le_sup_left.trans h.le)
  exact e ▸ hp

end Onsiteability.Cut
