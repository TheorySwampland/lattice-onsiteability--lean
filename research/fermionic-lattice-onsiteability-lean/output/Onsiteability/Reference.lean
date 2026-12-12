import Onsiteability.Regular
import Onsiteability.Ray

/-!
# Exact invariant vectors for the quotient-label construction

The normalized projection onto the uniform label vector is obtained by summing
one column of matrix units and dividing the resulting outer product by |B|.
On the even ray of the original factor, every conditional parity acts trivially.
The projection is fixed by left multiplication, including the scalar phase.
-/

noncomputable section
namespace Onsiteability

/-- Normalize the outer product of an unnormalized column with minimal source. -/
theorem Ray.transfer {S : StarSubalgebra ℂ Op} {Q Y : Op} (h : Ray S Q)
    (hy : Y ∈ S) (hq : Y * Q = Y) {n : ℂ} (hn : n ≠ 0) (hr : star n = n)
    (hnorm : star Y * Y = n • Q) :
    Ray S (n⁻¹ • (Y * star Y)) := by
  have ha : Y * star Y * Y = n • Y := by
    rw [mul_assoc, hnorm, mul_smul_comm, hq]
  have hne : Y * star Y ≠ 0 := by
    intro he
    rw [he, zero_mul] at ha
    have hz := (smul_eq_zero.mp ha.symm).resolve_left hn
    rw [hz, mul_zero] at hnorm
    exact h.ne ((smul_eq_zero.mp hnorm.symm).resolve_left hn)
  have hs : Q * star Y = star Y := by
    simpa only [star_mul, h.adj] using congrArg star hq
  refine ⟨S.smul_mem (mul_mem hy (star_mem hy)) _,
    smul_ne_zero (inv_ne_zero hn) hne, ?_, ?_, ?_⟩
  · rw [star_smul, star_inv₀, hr, star_mul, star_star]
  · rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc _ Y, ha, smul_mul_assoc,
      inv_smul_smul₀ hn]
  · intro X hx
    obtain ⟨z,hz⟩ := h.sandwich (star Y * X * Y) (mul_mem (mul_mem (star_mem hy) hx) hy)
    rw [← mul_assoc Q, ← mul_assoc Q, hs, mul_assoc _ Y Q, hq] at hz
    refine ⟨n⁻¹ * z, ?_⟩
    have he : Y * star Y * X * (Y * star Y) = z • (Y * star Y) := by
      calc
        _ = Y * (star Y * X * Y) * star Y := by simp only [mul_assoc]
        _ = _ := by rw [hz, mul_smul_comm, hq, smul_mul_assoc]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, he, mul_smul n⁻¹ z, smul_comm z n⁻¹]

namespace MatrixFactor

variable {B : Type} [Fintype B] [DecidableEq B] {S T : StarSubalgebra ℂ Op}
  (m : MatrixFactor S B) (o : B)

/-- The unnormalized uniform label column with initial label o. -/
def uniform : Op := ∑ i, m.E i o

theorem uniform_norm :
    star (m.uniform o) * m.uniform o = (Fintype.card B : ℂ) • m.E o o := by
  have he (i : B) : star (m.E i o) * m.uniform o = m.E o o := by
    rw [m.adj, uniform, Finset.mul_sum, Finset.sum_eq_single i, m.mul, ite_eq_left rfl]
    · intro j _ hj
      rw [m.mul, ite_eq_right (Ne.symm hj)]
    · simp
  calc
    _ = (∑ i, star (m.E i o)) * m.uniform o := by rw [← star_sum]; rfl
    _ = ∑ _i : B, m.E o o := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ he i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem uniform_ray {P : Op} (h : Ray S P) (hst : S ≤ T)
    (he : ∀ i j, m.E i j ∈ T) (ha : ∀ X ∈ T, m.HasEntries X) :
    let Y := m.uniform o * (P * m.E o o)
    Ray T ((Fintype.card B : ℂ)⁻¹ • (Y * star Y)) := by
  have hq := m.extend_ray h hst he ha o
  let Q := P * m.E o o
  let _ : Nonempty B := ⟨o⟩
  have hn : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : m.uniform o ∈ T := sum_mem (fun i _ ↦ he i o)
  apply hq.transfer (mul_mem ht hq.mem) (by rw [mul_assoc, hq.idem]) hn (by simp)
  have hc : Q * m.E o o = Q := by unfold Q; rw [mul_assoc, m.mul, ite_eq_left rfl]
  change star (m.uniform o * Q) * (m.uniform o * Q) = _
  rw [star_mul, show star Q = Q from hq.adj, mul_assoc, ← mul_assoc (star _),
    uniform_norm, smul_mul_assoc, mul_smul_comm, ← mul_assoc Q, hc]
  exact congrArg (fun X ↦ (Fintype.card B : ℂ) • X) hq.idem

end MatrixFactor

variable {G B : Type} [Group G] [Group B] [Fintype B] [DecidableEq B]
  {e : Extension G B} (s : Section e) (he : Central e)
  {R : Region} (m : MatrixFactor (localAlg R) B)

theorem kernelRep_fixes {P : Op} (hp : EvenRay R P) (t : Bit) :
    (kernelRep R t).val * P = P := by
  rcases bit_cases t with rfl | rfl
  · rw [map_one]; exact one_mul _
  · exact hp.2

theorem regularRep_fixes {P : Op} (hp : EvenRay R P) (o : B) (g : G) :
    (regularRep s m he g).val * (m.uniform o * (P * m.E o o)) =
      m.uniform o * (P * m.E o o) := by
  have eq (i : B) : m.E i o * (P * m.E o o) = P * m.E i o := by
    rw [← mul_assoc, (m.comm _ _ _ hp.1.mem).eq, mul_assoc, m.mul, ite_eq_left rfl]
  have hu : m.uniform o * (P * m.E o o) = ∑ i, P * m.E i o := by
    rw [MatrixFactor.uniform, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ eq i
  rw [hu, Finset.mul_sum]
  refine (Finset.sum_congr rfl (fun i _ ↦ ?_)).trans
    (Equiv.sum_comp (Equiv.mulLeft (e.rightHom g)) (fun i ↦ P * m.E i o))
  rw [regularRep_entry s he m _ _ _ hp.1.mem, kernelRep_fixes hp]
  rfl

variable {x : Address} (hx : x ∉ R.2) (σ : B ≃ Fin (level x + 1))

/-- The reference condition holds for all finite regions, including missing
fermion slots in a comparison of two restrictions. -/
theorem regularRep_reference :
    Reference e (R ⊔ (∅, {x})) (regularRep s (labelFactor hx σ) he) := by
  obtain ⟨P,hp⟩ := even_ray R
  let m := labelFactor hx σ
  have ha (X) (hX : X ∈ localAlg (R ⊔ (∅,{x}))) : m.HasEntries X := by
    intro i j
    obtain ⟨z,hz,h⟩ := spin_entries hx hX (σ i) (σ j)
    exact ⟨z,hz,fun a b ↦ h (σ a) (σ b)⟩
  have hq := m.uniform_ray 1 hp.1 (localAlg_mono le_sup_left)
    (fun _ _ ↦ spin_mem (x := x) (by simp) _ _) ha
  let Y := m.uniform 1 * (P * m.E 1 1)
  let Q := (Fintype.card B : ℂ)⁻¹ • (Y * star Y)
  have hf (g) : (regularRep s m he g).val * Q = Q := by
    have hv : (regularRep s m he g).val * Y = Y := regularRep_fixes s he m hp 1 g
    unfold Q
    rw [mul_smul_comm, ← mul_assoc, hv]
  refine ⟨Q,hq.mem,hq.ne,hq.adj,hq.idem,hq.sandwich,?_,hf _,hf⟩
  rw [← (regularRep_onsite s he hx σ).2]
  exact hf _

/-- One choice of dimension serves every region. Only one fresh bosonic slot
is required. All original modes, however many, retain their physical parity. -/
theorem has_regular_padding {G B : Type} [Group G] [Group B] [Finite B]
    {e : Extension G B} (he : Central e) :
    ∃ d : ℕ, d + 1 = Nat.card B ∧ ∀ (R : Region) (x : Address), level x = d → x ∉ R.2 →
      ∃ V : G →* U, Onsite e (R ⊔ (∅,{x})) V ∧ Reference e (R ⊔ (∅,{x})) V := by
  classical
  let _ := Fintype.ofFinite B
  obtain ⟨s⟩ := section_exists e
  have hn : 0 < Nat.card B := Nat.card_pos
  refine ⟨Nat.card B - 1, by omega, fun R x h hx ↦ ?_⟩
  have hd : Fintype.card B = level x + 1 := by rw [← Nat.card_eq_fintype_card]; omega
  let σ := Fintype.equivFinOfCardEq hd
  exact ⟨_,regularRep_onsite s he hx σ,regularRep_reference s he hx σ⟩

end Onsiteability
