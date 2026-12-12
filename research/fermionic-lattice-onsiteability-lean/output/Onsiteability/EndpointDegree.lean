import Onsiteability.AssociatorSupport

/-!
# Reading an endpoint degree by conjugation with local parity

The bit belongs to the actual operator. Its uniqueness is independent
of the choice of homogeneous left and right factors.
-/

noncomputable section
namespace Onsiteability

theorem bitSign_mul (b c : Bit) : bitSign (b*c) = bitSign b * bitSign c := by
  rcases bit_cases b with rfl|rfl <;> rcases bit_cases c with rfl|rfl <;> simp

theorem bitSign_injective : Function.Injective bitSign := by
  have ne : (1:Phase) ≠ -1 := by
    intro h
    have t : (1:ℂ) = -1 := congrArg Subtype.val h
    norm_num at t
  intro b c h
  rcases bit_cases b with rfl|rfl <;> rcases bit_cases c with rfl|rfl <;>
    simp [ne,Ne.symm ne] at h ⊢

def EndDegree (R : Region) (u : U) (b : Bit) :=
  act (regionParity R) u = phase (bitSign b) * u

variable {A B R S : Region} {u v w : U} {b c : Bit}

namespace EndDegree

theorem unique (h : EndDegree R u b) (k : EndDegree R u c) : b = c :=
  bitSign_injective (phase_injective (mul_right_cancel (h.symm.trans k)))

theorem mul (h : EndDegree R u b) (k : EndDegree R v c) : EndDegree R (u*v) (b*c) := by
  unfold EndDegree at *
  rw [act_mul,h,k,phase_pair phase phase_central,bitSign_mul]

theorem inv (h : EndDegree R u b) : EndDegree R u⁻¹ b⁻¹ := by
  have e : bitSign b⁻¹ = (bitSign b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← bitSign_mul,inv_mul_cancel,bitSign_one])
  unfold EndDegree at *
  rw [Pentagon.act_inv,h,phase_inv phase phase_central,e]

theorem even (h : LocalEven R u) : EndDegree R u 1 := by
  rw [EndDegree,bitSign_one,map_one,one_mul]
  exact Subtype.ext ((regionParity_conjugate h.1).trans h.2)

theorem odd_factor (m : u.val ∈ localAlg R) (h : IsOdd u.val) : EndDegree R u odd := by
  rw [EndDegree,bitSign_odd,phase_negative,neg_mul,one_mul]
  exact Subtype.ext ((regionParity_conjugate m).trans h)

theorem separate (s : Disjoint R S) (m : v.val ∈ localAlg S) : EndDegree R v 1 := by
  rw [EndDegree,bitSign_one,map_one,one_mul]
  exact Subtype.ext (Cut.ad_fixed (Cut.parity_external s m))

theorem left_iff (s : Disjoint R S) (m : v.val ∈ localAlg S) :
    EndDegree R (u*v) b ↔ EndDegree R u b := by
  have e : act (regionParity R) v = v := Subtype.ext (Cut.ad_fixed (Cut.parity_external s m))
  rw [EndDegree,EndDegree,act_mul,e,← mul_assoc,mul_left_inj]

theorem transport (h : EndDegree A u b) (hu : u.val ∈ localAlg A)
    (hw : Cut.Preserves w) (hm : (act w u).val ∈ localAlg R) :
    EndDegree R (act w u) b := by
  have e : act (regionParity R) (act w u) = act w (act (regionParity A) u) := by
    apply Subtype.ext
    change conjugate (regionParity R) (act w u).val =
      conjugate w (conjugate (regionParity A) u.val)
    rw [regionParity_conjugate hm,regionParity_conjugate hu]
    exact hw u.val
  unfold EndDegree at *
  rw [e,h,phase_act phase phase_central]

theorem pair_transport (h : EndDegree A (u*v) b) (s : Disjoint A B) (d : Disjoint R S)
    (hu : u.val ∈ localAlg A) (hv : v.val ∈ localAlg B)
    (hw : Cut.Preserves w) (hl : (act w u).val ∈ localAlg R) (hr : (act w v).val ∈ localAlg S) :
    EndDegree R (act w (u*v)) b := by
  rw [act_mul,left_iff d hr]
  exact ((left_iff s hv).mp h).transport hu hw hl

end EndDegree

theorem EndpointPair.degree (s : Disjoint R S) (h : EndpointPair R S u v) :
    ∃! b, EndDegree R (u*v) b := by
  have e : ∃ b, EndDegree R u b := by
    rcases h.2.2 with ⟨p,_⟩ | ⟨p,_⟩
    · exact ⟨1,EndDegree.even ⟨h.1,p⟩⟩
    · exact ⟨odd,EndDegree.odd_factor h.1 p⟩
  obtain ⟨b,hb⟩ := e
  exact ⟨b,(EndDegree.left_iff s h.2.1).mpr hb,
    fun _ e ↦ ((EndDegree.left_iff s h.2.1).mp e).unique hb⟩

end Onsiteability
