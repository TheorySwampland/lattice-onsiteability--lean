import Onsiteability.TangentColumn
import Onsiteability.PlainReference

/-! # Exact flat window of a genuine Euclidean lattice disk -/

noncomputable section
namespace Onsiteability.Tangent

variable {n k r : ℕ} {x : Site} {j : ℤ}

theorem disk_core (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (b : x ∈ box (12*k)) :
    x ∈ (disk n).core r ↔ x.2 < -(r:ℤ) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast p
  have hn : 100*(k:ℝ) ≤ n := by exact_mod_cast room p h
  have hl : (r:ℝ) ≤ k := by exact_mod_cast hr
  obtain ⟨m,t⟩ := box_real.mp b
  push_cast at m t
  rw [Disk.core,Disk.mem_sites]
  change ‖vector n x‖ ≤ (n:ℝ) + -(r:ℝ) ↔ _
  constructor
  · intro v
    have q := (Complex.im_le_norm (vector n x)).trans v
    rw [vertical_site] at q
    have e : (x.2:ℝ) < -(r:ℝ) := by linarith
    exact_mod_cast e
  · intro v
    have w : (x.2:ℝ)+1 ≤ -(r:ℝ) := by exact_mod_cast (show x.2 + 1 ≤ -(r:ℤ) by omega)
    have l := (abs_le.mp t).1
    have u := pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [sq_abs] at u
    have a : 0 ≤ (n:ℝ)+x.2+1/2 := by linarith
    have q := pow_le_pow_left₀ a (by linarith : (n:ℝ)+x.2+1/2 ≤ n-r-1/2) 2
    apply le_of_sq_le_sq _ (by linarith)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,horizontal_site,vertical_site]
    nlinarith only [u,q,size h,hk,hl,sq_nonneg ((k:ℝ)-1)]

theorem disk_sites (p : 1 ≤ k) (h : threshold k ≤ n) (b : x ∈ box (12*k)) :
    x ∈ (disk n).sites 0 ↔ x.2 < 0 := by
  simpa [Disk.core] using disk_core p h (Nat.zero_le _) b

theorem disk_belt (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (b : x ∈ box (12*k)) :
    x ∈ (plainCut (disk n)).belt (disk n) r ↔ -(r:ℤ) ≤ x.2 ∧ x.2 < 0 := by
  have o : (disk n).sites 0 ⊆ (disk n).outer r := (disk n).plain_inside r
  rw [Cut.belt,Disk.collar,Finset.mem_inter,Finset.mem_sdiff]
  change x ∈ (disk n).sites 0 ∧ _ ↔ _
  rw [disk_core p h hr b]
  have t := disk_sites p h b
  exact ⟨fun z ↦ ⟨le_of_not_gt z.2.2,t.mp z.1⟩,fun z ↦
    ⟨t.mpr z.2,o (t.mpr z.2),not_lt.mpr z.1⟩⟩

theorem disk_near (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (b : x ∈ (disk n).collar r) (q : |offset n x j| ≤ 4*(k:ℝ)) : x ∈ box (11*k) := by
  have v := room p h
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast p
  have le : (r:ℝ) ≤ k := by exact_mod_cast hr
  have z := arc_diameter (vector n x) (apex n) (Nat.cast_nonneg r)
    (show (r:ℝ) ≤ n by exact_mod_cast (show r ≤ n by omega))
    (Disk.in_collar b) (by simp) (-j)
  rw [arg_apex (by omega),Int.cast_neg,neg_mul,sub_neg_eq_add] at z
  have t : ‖vector n x - apex n‖ ≤ 10*(k:ℝ) := by
    unfold offset angle at q
    linarith
  have m := (Complex.abs_re_le_norm _).trans t
  have l := (Complex.abs_im_le_norm _).trans t
  simp [apex] at m l
  rw [box_real]
  push_cast
  obtain ⟨a,c⟩ := abs_le.mp l
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Onsiteability.Tangent
