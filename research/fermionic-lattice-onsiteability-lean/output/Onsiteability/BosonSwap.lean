import Onsiteability.BosonChart
import Onsiteability.ReferenceTensor

/-!
# An even swap between two encodings of the same bosonic space

Both encodings are realized in the existing faithful Hilbert space.
This auxiliary unitary implements the change of coordinates. It will be
used to transport the result back to the required single-device format.
-/

noncomputable section
namespace Onsiteability.Chart

variable {I : Type} [Fintype I] {R S : Region}
  (p : Chart R I) (q : Chart S I)
  (hr : R.1 = ∅) (hs : S.1 = ∅) (hd : Disjoint R S)

def exchange : Op := ∑ i, ∑ j, p.E i j * q.E j i

theorem exchange_mem : p.exchange q ∈ localAlg (R ⊔ S) :=
  sum_mem fun _ _ ↦ sum_mem fun _ _ ↦
    mul_mem (localAlg_mono le_sup_left (p.mem _ _)) (localAlg_mono le_sup_right (q.mem _ _))

include hr hd

theorem exchange_flip : p.exchange q = q.exchange p := by
  unfold exchange
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (p.comm q hr hd _ _ _ _).eq

theorem exchange_star : star (p.exchange q) = p.exchange q := by
  simp only [exchange,star_sum,star_mul,p.adj,q.adj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (p.comm q hr hd _ _ _ _).symm.eq

variable [DecidableEq I]

theorem exchange_mul (i j : I) :
    p.exchange q * p.E i j = ∑ a, p.E a j * q.E i a := by
  rw [exchange,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hh (b : I) : p.E a b * q.E b a * p.E i j =
      (if b = i then p.E a j else 0) * q.E b a := by
    rw [mul_assoc,(p.comm q hr hd i j b a).symm.eq,← mul_assoc,p.mul]
  rw [Finset.sum_mul,Finset.sum_eq_single i]
  · rw [hh,ite_eq_left rfl]
  · exact fun b _ h ↦ by rw [hh,ite_eq_right h,zero_mul]
  · simp

theorem mul_exchange (i j : I) :
    q.E i j * p.exchange q = ∑ a, p.E a j * q.E i a := by
  rw [exchange,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hh (b : I) : q.E i j * (p.E a b * q.E b a) =
      p.E a b * (if j = b then q.E i a else 0) := by
    rw [← mul_assoc,(p.comm q hr hd a b i j).symm.eq,mul_assoc,q.mul]
  rw [Finset.mul_sum,Finset.sum_eq_single j]
  · rw [hh,ite_eq_left rfl]
  · exact fun b _ h ↦ by rw [hh,ite_eq_right (Ne.symm h),mul_zero]
  · simp

theorem square_term (i j : I) :
    p.exchange q * (p.E i j * q.E j i) = p.E j j * q.E i i := by
  rw [← mul_assoc,p.exchange_mul q hr hd,Finset.sum_mul,Finset.sum_eq_single j]
  · rw [mul_assoc,q.mul,ite_eq_left rfl]
  · exact fun b _ h ↦ by rw [mul_assoc,q.mul,ite_eq_right h,mul_zero]
  · simp

theorem exchange_square : p.exchange q * p.exchange q = 1 := by
  conv_lhs =>
    rhs
    unfold exchange
  simp_rw [Finset.mul_sum,p.square_term q hr hd,← Finset.sum_mul,p.total,one_mul,q.total]

def swap (hr : R.1 = ∅) (hd : Disjoint R S) : U :=
  ⟨p.exchange q,by
    rw [Unitary.mem_iff,p.exchange_star q hr hd,p.exchange_square q hr hd]
    exact ⟨rfl,rfl⟩⟩

theorem swap_square : p.swap q hr hd * p.swap q hr hd = 1 :=
  Subtype.ext (p.exchange_square q hr hd)

theorem swap_E (i j : I) : conjugate (p.swap q hr hd) (p.E i j) = q.E i j := by
  rw [conjugate_apply]
  change p.exchange q * _ * star (p.exchange q) = _
  rw [p.exchange_star q hr hd,p.exchange_mul q hr hd,← p.mul_exchange q hr hd,mul_assoc,
    p.exchange_square q hr hd,mul_one]

theorem swap_into {X : Op} (hx : X ∈ localAlg R) :
    conjugate (p.swap q hr hd) X ∈ localAlg S := by
  obtain ⟨z,rfl⟩ := p.expand hx
  simp only [map_sum,map_smul,p.swap_E q hr hd]
  exact sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ (localAlg S).smul_mem (q.mem _ _) _

include hs

theorem swap_flip : p.swap q hr hd = q.swap p hs hd.symm :=
  Subtype.ext (p.exchange_flip q hr hd)

theorem swap_local : LocalEven (R ⊔ S) (p.swap q hr hd) := by
  refine ⟨p.exchange_mem q,?_⟩
  rw [IsEven,← regionParity_conjugate (show (p.swap q hr hd).val ∈ _ from p.exchange_mem q),
    parity_bosonic (by simp [hr,hs]),conjugate_one]

end Onsiteability.Chart
