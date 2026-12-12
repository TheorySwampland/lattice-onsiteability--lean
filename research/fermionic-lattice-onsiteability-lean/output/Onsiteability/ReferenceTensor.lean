import Onsiteability.TraceTensor
import Onsiteability.Product

/-!
# Products of reference vectors on disjoint graded registers

Use the tensor basis and faithful trace pairing for nonvanishing. The
corner test is extended linearly from products, including odd-by-odd
matrix entries. Only the two reference projections have to be even.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

theorem trace_detect {R : Region} {X : Op} (hx : X ∈ localAlg R) (hn : X ≠ 0) :
    ∃ Y ∈ localAlg R, normalizedTrace R (star Y * X) ≠ 0 := by
  let p := TraceBasis.standard R
  obtain ⟨z,hz⟩ := p.expansion hx
  by_contra! h
  have he (i) : z i = 0 := by rw [← p.coefficient z i,hz,h _ (p.mem i)]
  exact hn (hz.symm.trans (by simp [he]))

theorem disjoint_mul_ne {R S : Region} (hd : Disjoint R S) {X Y : Op}
    (hx : X ∈ localAlg R) (hy : Y ∈ localAlg S) (hn : X ≠ 0) (hm : Y ≠ 0) : X * Y ≠ 0 := by
  obtain ⟨U,hu,h₁⟩ := trace_detect hx hn
  obtain ⟨V,hv,h₂⟩ := trace_detect hy hm
  have h := pairing_product hd hu hx hv hy
  intro he
  rw [he,mul_zero,normalizedTrace,patchTrace_zero,zero_div] at h
  exact mul_ne_zero h₁ h₂ h.symm

theorem op_interchange {a b : Op} (h : Commute a b) (u v : Op) :
    u * a * (b * v) = u * b * (a * v) := by
  rw [mul_assoc,← mul_assoc a,h.eq,mul_assoc,mul_assoc]

namespace EvenRay
variable {R S : Region} {P Q : Op}

theorem even (h : EvenRay R P) : IsEven P := by
  have hh := congrArg star h.2
  rw [star_mul,h.1.adj] at hh
  rw [IsEven,← regionParity_conjugate h.1.mem,conjugate_apply,h.2,hh]

theorem tensor_entry (hp : EvenRay R P) (hq : EvenRay S Q) (hd : Disjoint R S)
    {X Y : Op} (hx : X ∈ localAlg R) (hy : Y ∈ localAlg S) :
    ∃ z : ℂ, P*Q * (X*Y) * (P*Q) = z • (P*Q) := by
  obtain ⟨z,hz⟩ := hp.1.sandwich X hx
  obtain ⟨w,hw⟩ := hq.1.sandwich Y hy
  have h₁ := commute_external (Prod.disjoint_iff.mp hd.symm) hq.1.mem hq.even hx
  have h₂ := commute_external (Prod.disjoint_iff.mp hd) hp.1.mem hp.even (mul_mem hq.1.mem hy)
  refine ⟨z*w,?_⟩
  rw [op_interchange h₁,op_interchange h₂.symm,hz,hw,
    smul_mul_assoc,mul_smul_comm,smul_smul]

theorem tensor (hp : EvenRay R P) (hq : EvenRay S Q) (hd : Disjoint R S) :
    EvenRay (R ⊔ S) (P*Q) := by
  have hc := commute_external (Prod.disjoint_iff.mp hd) hp.1.mem hp.even hq.1.mem
  have hm : P * Q ∈ localAlg (R ⊔ S) :=
    mul_mem (localAlg_mono le_sup_left hp.1.mem) (localAlg_mono le_sup_right hq.1.mem)
  refine ⟨⟨hm,disjoint_mul_ne hd hp.1.mem hq.1.mem hp.1.ne hq.1.ne,?_,?_,?_⟩,?_⟩
  · rw [star_mul,hp.1.adj,hq.1.adj,hc.eq]
  · rw [mul_assoc,← mul_assoc Q,hc.symm.eq,mul_assoc P Q,hq.1.idem,← mul_assoc,hp.1.idem]
  · intro X hx
    let _ : Fintype (Label R × Label R) := inferInstance
    let _ : Fintype (Label S × Label S) := inferInstance
    let p := TraceBasis.standard R
    let q := TraceBasis.standard S
    obtain ⟨c,rfl⟩ := (p.tensor q hd).expansion hx
    choose z hz using fun i : (Label R × Label R) × (Label S × Label S) ↦
      hp.tensor_entry hq hd (p.mem i.1) (q.mem i.2)
    refine ⟨∑ i, c i * z i,?_⟩
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm,smul_mul_assoc,← smul_smul]
    exact congrArg (c i • ·) (hz i)
  · rw [regionParity_sup hd]
    change (regionParity R).val * (regionParity S).val * (P*Q) = _
    have ht := commute_external (Prod.disjoint_iff.mp hd.symm)
      (regionParity_local S).1 (regionParity_local S).2 hp.1.mem
    rw [mul_assoc,← mul_assoc (regionParity S).val,ht.eq,mul_assoc P,hq.2,← mul_assoc,hp.2]

end EvenRay

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {R S : Region}
  {v w : G →* U}

theorem Reference.tensor (_hv : Onsite e R v) (hw : Onsite e S w) (hd : Disjoint R S)
    (rv : Reference e R v) (rw' : Reference e S w) (hc : ∀ g k, Commute (v g) (w k)) :
    Reference e (R ⊔ S) (pairRep v w hc) := by
  obtain ⟨P,hp,hn,ha,hi,hs,he,_,hf⟩ := rv
  obtain ⟨Q,hq,hm,hb,hj,ht,hdq,_,hg⟩ := rw'
  have H := (show EvenRay R P from ⟨⟨hp,hn,ha,hi,hs⟩,he⟩).tensor
    (show EvenRay S Q from ⟨⟨hq,hm,hb,hj,ht⟩,hdq⟩) hd
  have hfix (g : G) : (pairRep v w hc g).val * (P*Q) = P*Q := by
    change (v g).val * (w g).val * (P*Q) = _
    have h := commute_external (Prod.disjoint_iff.mp hd.symm) (hw.1 g).1 (hw.1 g).2 hp
    rw [mul_assoc,← mul_assoc (w g).val,h.eq,mul_assoc P,hg,← mul_assoc,hf]
  exact ⟨_,H.1.mem,H.1.ne,H.1.adj,H.1.idem,H.1.sandwich,H.2,hfix _,hfix⟩

end Onsiteability
