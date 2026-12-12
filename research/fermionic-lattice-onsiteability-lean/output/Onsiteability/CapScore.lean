import Onsiteability.GradeAssociator

/-! # Left-cap measurement with the input convention for group cochains -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L] {d : ℕ}
variable {F : Mask} {l h : ℤ} {S : Finset Point}
  {e a b : G → Density.Rule L A} {c : G → G → Density.Rule L A}

def cap (F : Mask) (d : ℕ) (S : Finset Point) (x : Config L) (v : Density.Rule L A) :=
  ∑ i ∈ S, arcValue F east d x v i

theorem cap_degree (u : Degree.Lifts e a b c) (o : L) (q : Column F l h) (p : l ≤ h)
    (left : lower l ∈ S) (right : upper h ∉ S) (d : ℕ) (x : Config L) (g j k : G) :
    cap F d S x (c j k) - cap F d S x (c (g*j) k) +
      cap F d S x (c g (j*k)) - cap F d S (k • x) (c g j) = Degree.strong o c g j k := by
  simp only [cap,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun i _ ↦ arc_degree u o q p d x g j k i).trans (by
    rw [Finset.sum_sub_distrib]
    simp [left,right])

/-- The degrees of the interval cochain are evaluated on the input
before the combined shift gh. The defect itself preserves the label. -/
def score (F : Mask) (d : ℕ) (S : Finset Point) (c : G → G → Density.Rule L A)
    (g j : G) (x : Config L) := cap F d S ((g*j)⁻¹ • x) (c g j)

theorem score_gamma (u : Degree.Lifts e a b c) (o : L) (q : Column F l h) (p : l ≤ h)
    (left : lower l ∈ S) (right : upper h ∉ S) (d : ℕ) (x : Config L) (g j k : G) :
    score F d S c g j x + score F d S c (g*j) k x -
      (score F d S c j k (g⁻¹ • x) + score F d S c g (j*k) x) = -Degree.strong o c g j k := by
  have t := cap_degree u o q p left right d ((g*j*k)⁻¹ • x) g j k
  have r : k • (g*j*k)⁻¹ • x = (g*j)⁻¹ • x := by rw [mul_inv_rev,mul_smul,smul_inv_smul]
  rw [r] at t
  simp only [score,← mul_smul,← mul_inv_rev,← mul_assoc]
  rw [← t]
  abel

end Onsiteability.Plaquette
