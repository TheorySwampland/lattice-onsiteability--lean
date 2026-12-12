import Onsiteability.MatrixIntertwiner

/-! # Exact unitary implementation of a complete matrix table -/

noncomputable section
namespace Onsiteability.Cut

variable {R : Region} {X : Op}

theorem trace_root (hx : X ∈ localAlg R) (hn : X ≠ 0) :
    ∃ c : ℂ, star c = c ∧ c * c * normalizedTrace R (star X * X) = 1 := by
  let p := TraceBasis.standard R
  obtain ⟨z,ez⟩ := p.expansion hx
  let a := ∑ i, ‖z i‖ ^ 2
  have ha : normalizedTrace R (star X * X) = (a : ℂ) := by
    rw [← ez,p.square]
  have ne : (a : ℂ) ≠ 0 := fun he ↦ hn (normalizedTrace_faithful hx (ha.trans he))
  have h : 0 ≤ a := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  refine ⟨(Real.sqrt a : ℂ)⁻¹,by simp,?_⟩
  rw [← mul_inv,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt h,ha,inv_mul_cancel₀ ne]

namespace Table
variable {I : Type} [Fintype I] (p q : Table R I)

theorem conjugator (sz : Fintype.card I = states R) :
    ∃ w : U, w.val ∈ localAlg R ∧ ∀ i j, conjugate w (p.E i j) = q.E i j := by
  obtain ⟨X,hx,hn,h⟩ := p.exists_intertwiner q
  obtain ⟨c,hc,hs⟩ := trace_root hx hn
  have h₁ := h.square sz hx
  have h₂ := h.adjoint.square sz (star_mem hx)
  rw [star_star,normalizedTrace_mul_comm hx (star_mem hx)] at h₂
  have hu : c • X ∈ unitary Op := by
    rw [Unitary.mem_iff,star_smul,hc,smul_mul_assoc,mul_smul_comm,smul_smul,h₁,
      smul_smul,hs,one_smul,smul_mul_assoc,mul_smul_comm,smul_smul,h₂,smul_smul,hs,one_smul]
    exact ⟨rfl,rfl⟩
  let w : U := ⟨c • X,hu⟩
  exact ⟨w,(localAlg R).smul_mem hx c,(h.smul c).unitary (w := w)⟩

variable {J : Type} [Fintype J] (r s : Table R J)

def tensor (h : ∀ i j k l, Commute (p.E i j) (r.E k l)) : Table R (I × J) where
  E i j := p.E i.1 j.1 * r.E i.2 j.2
  mem i j := mul_mem (p.mem i.1 j.1) (r.mem i.2 j.2)
  adj i j := by rw [star_mul,p.adj,r.adj,(h _ _ _ _).eq]
  mul i j k l := by
    rw [mul_assoc,← mul_assoc (r.E _ _),(h _ _ _ _).symm.eq,mul_assoc,← mul_assoc,
      p.mul,r.mul,Prod.ext_iff]
    split_ifs <;> simp_all
  total := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,r.total,mul_one,p.total]

theorem tensor_left (h : ∀ i j k l, Commute (p.E i j) (r.E k l))
    (k : ∀ i j a b, Commute (q.E i j) (s.E a b)) {w : U}
    (hw : ∀ i j, conjugate w ((p.tensor r h).E i j) = (q.tensor s k).E i j) (i j : I) :
    conjugate w (p.E i j) = q.E i j := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ ↦ hw (i,a) (j,a)
  simpa only [tensor,← map_sum,← Finset.mul_sum,r.total,s.total,mul_one] using he

end Table
end Onsiteability.Cut
