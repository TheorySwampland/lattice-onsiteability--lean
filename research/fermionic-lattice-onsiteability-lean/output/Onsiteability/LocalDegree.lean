import Onsiteability.VertexTable

/-!
# Homogeneous local unitaries and the degree of an arbitrary regional cut

Use the operator equation with the actual regional parity. In
particular a degree can be combined across disjoint regions without
choosing any decomposition of the unitary.
-/

noncomputable section
namespace Onsiteability

variable {R S T : Region} {u v w : U} {b c : Bit}

theorem EndDegree.join (h : EndDegree R u b) (k : EndDegree S u c) (s : Disjoint R S) :
    EndDegree (R ⊔ S) u (b*c) := by
  unfold EndDegree at *
  rw [regionParity_sup s,← act_act,k,phase_act phase phase_central,h,← mul_assoc,
    ← map_mul,bitSign_mul,mul_comm (bitSign c)]

theorem EndDegree.union {ι : Type} {I : Finset ι} {t : ι → Region} {a : ι → Bit}
    (s : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (t i) (t j))
    (h : ∀ i ∈ I, EndDegree (t i) u (a i)) :
    EndDegree (I.sup t) u (∏ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,Finset.prod_empty,EndDegree,parity_bosonic rfl,one_act,bitSign_one,
      map_one,one_mul]
  | @insert i I hi ih =>
    have m := Finset.mem_insert_self i I
    have t' := Finset.subset_insert i I
    have d : Disjoint (t i) (I.sup t) := Finset.disjoint_sup_right.mpr
      fun j hj ↦ s i m j (t' hj) (fun e ↦ hi (e.symm ▸ hj))
    rw [Finset.sup_insert,Finset.prod_insert hi]
    exact (h i m).join (ih (fun j hj k hk ↦ s _ (t' hj) _ (t' hk))
      (fun j hj ↦ h _ (t' hj))) d

theorem EndDegree.parity_action (h : EndDegree R u b) :
    act u (regionParity R) = (phase (bitSign b))⁻¹ * regionParity R := by
  have e := congrArg (fun v ↦ v * regionParity R) h
  change regionParity R * u * (regionParity R)⁻¹ * regionParity R =
    phase (bitSign b) * u * regionParity R at e
  rw [inv_mul_cancel_right] at e
  rw [eq_inv_mul_iff_mul_eq,act,← mul_assoc,← mul_assoc,← e,mul_inv_cancel_right]

theorem EndDegree.congr (h : EndDegree R u b) (k : EndDegree R v c)
    (q : Cut.AgreesOn u v R) : b = c := by
  have e : act u (regionParity R) = act v (regionParity R) :=
    Subtype.ext (q _ (regionParity_local R).1)
  rw [h.parity_action,k.parity_action] at e
  exact bitSign_injective (phase_injective (inv_injective (mul_right_cancel e)))

def LocalDegree (R : Region) (u : U) (b : Bit) : Prop :=
  u.val ∈ localAlg R ∧ EndDegree R u b

namespace LocalDegree

theorem even (l : LocalEven R u) : LocalDegree R u 1 := ⟨l.1,EndDegree.even l⟩

theorem odd_unit (l : u.val ∈ localAlg R) (h : IsOdd u.val) : LocalDegree R u odd :=
  ⟨l,EndDegree.odd_factor l h⟩

theorem one (R : Region) : LocalDegree R 1 1 := even (LocalEven.one R)

theorem isEven (h : LocalDegree R u 1) : LocalEven R u := by
  have k := h.2
  rw [EndDegree,bitSign_one,map_one,one_mul] at k
  exact ⟨h.1,(regionParity_conjugate h.1).symm.trans (congrArg Subtype.val k)⟩

theorem isOdd (h : LocalDegree R u odd) : IsOdd u.val := by
  have k := h.2
  rw [EndDegree,bitSign_odd,phase_negative,neg_mul,one_mul] at k
  exact (regionParity_conjugate h.1).symm.trans (congrArg Subtype.val k)

theorem mul (h : LocalDegree R u b) (k : LocalDegree R v c) : LocalDegree R (u*v) (b*c) :=
  ⟨mul_mem h.1 k.1,h.2.mul k.2⟩

theorem inv (h : LocalDegree R u b) : LocalDegree R u⁻¹ b⁻¹ :=
  ⟨star_mem h.1,h.2.inv⟩

theorem transport (h : LocalDegree R u b) (p : Cut.Preserves w) (k : Carries w R S) :
    LocalDegree S (act w u) b := ⟨k _ h.1,h.2.transport h.1 p (k _ h.1)⟩

theorem mono (h : LocalDegree R u b) (r : R ≤ S) : LocalDegree S u b := by
  have l : Carries 1 R S := fun _ hx ↦ by rw [conjugate_one]; exact localAlg_mono r hx
  simpa only [one_act] using h.transport (Cut.preserves_even (LocalEven.one ⊥).2) l

theorem external (h : LocalDegree R u b) (d : Disjoint R S) :
    Cut.AgreesOn u (parityPower (regionParity S) b) S := by
  intro X hx
  rcases bit_cases b with rfl|rfl
  · rw [parityPower_one,h.isEven.fixes (Prod.disjoint_iff.mp d) hx,conjugate_one]
  rw [parityPower_odd,regionParity_conjugate hx,conjugate_apply,
    ((Cut.local_pair d.symm) _ h.1 _ hx).2 h.isOdd,mul_assoc,u.property.2,mul_one]

theorem normalizes_external (h : LocalDegree R u b) (d : Disjoint R S) :
    Cut.Normalizes u S := by
  rcases bit_cases b with rfl|rfl
  · exact Cut.Normalizes.disjoint h.isEven d
  exact Cut.Normalizes.odd_external d h.1 h.isOdd

theorem cross (h : LocalDegree R u b) (k : LocalDegree S v c) (d : Disjoint R S) :
    act u v = phase (crossingSign b c) * v := by
  have e : act u v = act (parityPower (regionParity S) b) v := Subtype.ext (h.external d _ k.1)
  rw [e]
  rcases bit_cases b with rfl|rfl
  · simp
  rcases bit_cases c with rfl|rfl <;> simpa [EndDegree] using k.2

end LocalDegree
end Onsiteability
