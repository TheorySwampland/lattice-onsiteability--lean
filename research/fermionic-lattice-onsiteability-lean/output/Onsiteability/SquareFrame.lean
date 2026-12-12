import Onsiteability.TangentStrip

/-!
# The half-open square below the same horizontal line

The side length is 2n. The top row has height -1. Tie breaking at
corners is unnecessary for the angular coordinate about the center.
-/

noncomputable section
namespace Onsiteability.Tangent
open Real

def inset (n r : ℕ) : Finset Site :=
  Finset.Ico (-(n:ℤ)+r) ((n:ℤ)-r) ×ˢ Finset.Ico (-2*(n:ℤ)+r) (-(r:ℤ))

def square (n : ℕ) := inset n 0
def frame (n r : ℕ) := square n \ inset n r

variable {n k r : ℕ} {x : Site} {j : ℤ}

theorem mem_inset : x ∈ inset n r ↔
    (-(n:ℤ)+r ≤ x.1 ∧ x.1 < (n:ℤ)-r) ∧ (-2*(n:ℤ)+r ≤ x.2 ∧ x.2 < -(r:ℤ)) := by
  simp only [inset,Finset.mem_product,Finset.mem_Ico]

theorem mem_square : x ∈ square n ↔
    (-(n:ℤ) ≤ x.1 ∧ x.1 < n) ∧ (-2*(n:ℤ) ≤ x.2 ∧ x.2 < 0) := by
  simp [square,mem_inset]

theorem inset_sub (n r : ℕ) : inset n r ⊆ square n := by
  intro x hx
  rw [mem_inset] at hx
  rw [mem_square]
  omega

theorem inset_window (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (b : x ∈ box (12*k)) : x ∈ inset n r ↔ x.2 < -(r:ℤ) := by
  have hn := room p h
  rw [mem_box] at b
  rw [mem_inset]
  omega

theorem square_window (p : 1 ≤ k) (h : threshold k ≤ n) (b : x ∈ box (12*k)) :
    x ∈ square n ↔ x.2 < 0 := by
  simpa [square] using inset_window p h (Nat.zero_le _) b

theorem frame_window (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (b : x ∈ box (12*k)) : x ∈ frame n r ↔ -(r:ℤ) ≤ x.2 ∧ x.2 < 0 := by
  rw [frame,Finset.mem_sdiff,square_window p h b,inset_window p h hr b]
  omega

theorem frame_lower (b : x ∈ frame n r) : (n:ℝ)-r ≤ ‖vector n x‖ := by
  rw [frame,Finset.mem_sdiff,mem_inset] at b
  have l := abs_le.mp (Complex.abs_re_le_norm (vector n x))
  have m := abs_le.mp (Complex.abs_im_le_norm (vector n x))
  rw [horizontal_site] at l
  rw [vertical_site] at m
  by_contra! e
  apply b.2
  have x₁ : -(n:ℝ)+r ≤ x.1 := by linarith
  have x₂ : (x.1:ℝ) < n-r := by linarith
  have y₁ : -2*(n:ℝ)+r-1 < x.2 := by linarith
  have y₂ : (x.2:ℝ) < -(r:ℝ) := by linarith
  have t : -2*(n:ℤ)+r-1 < x.2 := by exact_mod_cast y₁
  exact ⟨⟨by exact_mod_cast x₁,by exact_mod_cast x₂⟩,by omega,by exact_mod_cast y₂⟩

theorem square_upper (b : x ∈ square n) : ‖vector n x‖ ≤ 2*(n:ℝ) := by
  obtain ⟨⟨l,r⟩,a,v⟩ := mem_square.mp b
  have y : x.2 ≤ -1 := by omega
  have y' : (x.2:ℝ) ≤ -1 := by exact_mod_cast y
  have z : -2*(n:ℝ) ≤ x.2 := by exact_mod_cast a
  have h : |(x.1:ℝ)| ≤ n := by exact_mod_cast (show |x.1| ≤ (n:ℤ) by rw [abs_le]; omega)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [horizontal_site,vertical_site,two_mul]
  exact add_le_add h (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem frame_near (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (b : x ∈ frame n r) (q : |offset n x j| ≤ 4*(k:ℝ)) : x ∈ box (11*k) := by
  have m := room p h
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast p
  have t := positive_im (by linarith : 1 ≤ 100*(k:ℝ)) (size h)
    (by unfold offset at q; linarith : |(n:ℝ)*angle (vector n x) j| ≤ 100*(k:ℝ))
  rw [vertical_site] at t
  have low : -(n:ℤ)-1 < x.2 := by exact_mod_cast (by linarith : -(n:ℝ)-1 < x.2)
  have e := square_upper (Finset.mem_sdiff.mp b).1
  have c : |(x.1:ℝ)| ≤ 8*(k:ℝ) := by
    have z := mul_le_mul e (abs_sin_le_abs (x := angle (vector n x) j))
      (abs_nonneg _) (by positivity)
    have id := congrArg (fun a : ℝ ↦ |a|) (horizontal (vector n x) j)
    rw [abs_mul,abs_of_nonneg (norm_nonneg _),horizontal_site,abs_neg] at id
    rw [id] at z
    rw [offset,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at q
    nlinarith only [q,z]
  have cx : |x.1| ≤ 8*(k:ℤ) := by exact_mod_cast c
  rw [abs_le] at cx
  rw [frame,Finset.mem_sdiff,mem_square,mem_inset] at b
  rw [mem_box]
  omega

end Onsiteability.Tangent
