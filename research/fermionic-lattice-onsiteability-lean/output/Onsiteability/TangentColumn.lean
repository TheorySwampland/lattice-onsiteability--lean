import Onsiteability.TangentDisk

/-! # Arclength windows select exactly the specified integer columns -/

noncomputable section
namespace Onsiteability.Tangent
open Real

variable {n k : ℕ} {x : Site} {j a b : ℤ}

def between (n : ℕ) (a : ℤ) : ℝ := origin n + a + 1/2

theorem norm_error (p : 1 ≤ k) (h : x ∈ box (12*k)) :
    |‖vector n x‖-(n:ℝ)| ≤ 25*(k:ℝ) := by
  have v := (abs_norm_sub_norm_le (vector n x) (apex n)).trans (near_apex p h)
  rw [norm_apex] at v
  exact v

theorem offset_exists (p : 1 ≤ k) (h : threshold k ≤ n) (b : x ∈ box (12*k)) :
    ∃ j, |offset n x j| ≤ 100*(k:ℝ) := by
  have m := room p h
  have l : 100*(k:ℝ) ≤ n := by exact_mod_cast m
  have w := abs_le.mp (norm_error (n := n) p b)
  obtain ⟨i,t⟩ := angular_near (vector n x) (apex n) (Nat.cast_nonneg n)
    (by linarith) (by rw [norm_apex]; linarith)
  refine ⟨-i,?_⟩
  rw [arg_apex (by omega)] at t
  rw [offset,angle,Int.cast_neg,neg_mul,← sub_eq_add_neg]
  linarith [near_apex (n := n) p b]

theorem offset_error (p : 1 ≤ k) (h : threshold k ≤ n) (b : x ∈ box (12*k))
    (t : |offset n x j| ≤ 100*(k:ℝ)) : |offset n x j - -(x.1:ℝ)| < 1/2 := by
  have e : 1 ≤ (k:ℝ) := by exact_mod_cast p
  have v := linear_error (by linarith : 1 ≤ 100*(k:ℝ)) (size h)
    (show |(n:ℝ) * angle (vector n x) j| ≤ 100*(k:ℝ) from t)
    (by linarith [norm_error (n := n) p b] : |‖vector n x‖-(n:ℝ)| ≤ 100*(k:ℝ))
  rw [horizontal,horizontal_site] at v
  exact v

theorem discrete {z : ℝ} {i : ℤ} (a b : ℤ) (m : |z-(i:ℝ)| < 1/2) :
    ((a:ℝ)+1/2 ≤ z ∧ z < (b:ℝ)+1/2) ↔ a < i ∧ i ≤ b := by
  obtain ⟨l,r⟩ := abs_lt.mp m
  constructor
  · rintro ⟨u,v⟩
    have e : (a:ℝ) < i := by linarith
    have f : (i:ℝ) < b+1 := by linarith
    have e' : a < i := by exact_mod_cast e
    have f' : i < b+1 := by exact_mod_cast f
    omega
  · rintro ⟨u,v⟩
    have u' : (a:ℝ)+1 ≤ i := by exact_mod_cast (show a+1 ≤ i by omega)
    have v' : (i:ℝ) ≤ b := by exact_mod_cast v
    constructor <;> linarith

theorem columns {s : CircleNet} (p : 1 ≤ k) (h : threshold k ≤ n)
    (c : s.coord = coord n) (d : s.period = (disk n).circumference)
    (near : ∀ y ∈ s.active, ∀ i, |offset n y i| ≤ 4*(k:ℝ) → y ∈ box (11*k))
    (l : -(3*(k:ℤ)) ≤ a) (r : b ≤ 3*(k:ℤ)) :
    x ∈ s.slice (between n a) (between n b) ↔
      x ∈ s.active ∧ x ∈ box (11*k) ∧ a < -x.1 ∧ -x.1 ≤ b := by
  have e : 1 ≤ (k:ℝ) := by exact_mod_cast p
  have lift (i : ℤ) : s.lift x i = origin n + offset n x i := by
    rw [CircleNet.lift,c,d,offset_eq]
  have test (i : ℤ) (hx : x ∈ box (11*k)) (m : |offset n x i| ≤ 100*(k:ℝ)) :
      (between n a ≤ s.lift x i ∧ s.lift x i < between n b) ↔ a < -x.1 ∧ -x.1 ≤ b := by
    have z : |offset n x i - ((-x.1:ℤ):ℝ)| < 1/2 := by
      rw [Int.cast_neg]
      exact offset_error p h (box_mono (by omega) hx) m
    rw [← discrete a b z,lift,between,between]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  rw [s.mem]
  constructor
  · rintro ⟨v,i,u,t⟩
    have f : |offset n x i| ≤ 4*(k:ℝ) := by
      have l' : -(3*(k:ℝ)) ≤ a := by exact_mod_cast l
      have r' : (b:ℝ) ≤ 3*k := by exact_mod_cast r
      rw [lift,between] at u t
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hx := near _ v i f
    exact ⟨v,hx,(test i hx (by linarith)).mp ⟨u,t⟩⟩
  · rintro ⟨v,hx,m⟩
    obtain ⟨i,t⟩ := offset_exists p h (box_mono (by omega) hx)
    exact ⟨v,i,(test i hx t).mpr m⟩

end Onsiteability.Tangent
