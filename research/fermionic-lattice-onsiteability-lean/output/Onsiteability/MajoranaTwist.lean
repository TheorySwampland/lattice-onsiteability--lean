import Onsiteability.Regular
import Onsiteability.Majorana
import Onsiteability.Padding

/-!
# The actual spin sign of a rotated Majorana

On a graded regular register, Ad(V(g))(c) c lives in the bosonic control
factor. The formula below computes its diagonal on every label, also for
noncentral g. It is used with the *same* representation at the parity
element and in the section action.
-/

noncomputable section
namespace Onsiteability

theorem parity_majorana {R : Region} {x : Address} (hx : x ∈ R.1) :
    act (regionParity R) (majorana x) = -majorana x :=
  Subtype.ext ((regionParity_conjugate (majorana_mem hx)).trans (majorana_odd x))

def bitSign (t : Bit) : Phase := parityPower (-1) t

@[simp] theorem bitSign_one : bitSign 1 = 1 := parityPower_one _
@[simp] theorem bitSign_odd : bitSign odd = -1 := parityPower_odd _

theorem kernel_sandwich {R : Region} {x : Address} (hx : x ∈ R.1) (t : Bit) :
    majorana x * kernelRep R t * majorana x = kernelRep R t * phase (bitSign t) := by
  rcases bit_cases t with rfl | rfl
  · simp
  rw [bitSign_odd,phase_negative]
  change majorana x * regionParity R * majorana x = regionParity R * (-1)
  have h := congrArg (fun u ↦ u * regionParity R) (parity_majorana hx)
  change regionParity R * majorana x * (regionParity R)⁻¹ * regionParity R =
    -majorana x * regionParity R at h
  rw [inv_mul_cancel_right, neg_mul] at h
  rw [neg_eq_iff_eq_neg.mp h.symm, neg_mul, mul_assoc, majorana_self, mul_one,
    mul_neg, mul_one]

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

/-- The even relative operator, not assumed to be a number. -/
def majoranaTwist (V : G →* U) (x : Address) (g : G) : U :=
  act (V g) (majorana x) * majorana x

theorem twist_mul_c (V : G →* U) (x : Address) (g : G) :
    majoranaTwist V x g * majorana x = act (V g) (majorana x) := by
  rw [majoranaTwist,mul_assoc,majorana_self,mul_one]

theorem twist_cocycle (V : G →* U) (x : Address) (g h : G) :
    act (V g) (majoranaTwist V x h) * majoranaTwist V x g = majoranaTwist V x (g*h) := by
  have hc : act (V g) (majorana x) * act (V g) (majorana x) = 1 := by
    rw [← act_mul, majorana_self, act_one]
  rw [majoranaTwist,act_mul,act_act,majoranaTwist,majoranaTwist,map_mul V]
  rw [mul_assoc,← mul_assoc (act (V g) (majorana x)),hc,one_mul]

/-- Exact grading on this mode forces the kernel contribution to be a sign. -/
theorem twist_kernel {V : G →* U} {R : Region} (hv : Onsite e R V)
    {x : Address} (hx : x ∈ R.1) (t : Bit) :
    majoranaTwist V x (e.inl t) = phase (bitSign t) := by
  rcases bit_cases t with rfl | rfl
  · simp [majoranaTwist]
  change act (V (parity e)) (majorana x) * majorana x = _
  rw [hv.2,parity_majorana hx,neg_mul,majorana_self,bitSign_odd,phase_negative]

/-- All rotations of this Majorana differ from it by a local spin operator. -/
def SpinTwist (V : G →* U) (x z : Address) : Prop :=
  ∀ g, LocalEven (∅,{z}) (majoranaTwist V x g)

section Register
variable [Fintype B] [DecidableEq B] (s : Section e) (he : Central e)
  {R : Region} (m : MatrixFactor (localAlg R) B)
  {x : Address} (hx : x ∈ R.1)

include hx in
theorem regular_sandwich (g : G) :
    (majorana x).val * (regularRep s m he g).val * (majorana x).val =
    (regularRep s m he g).val * m.column id (fun b ↦ phase (bitSign (multiplier s g b))) := by
  rw [regularRep_val,m.column_mul _ _ _ _ (fun _ ↦ (phase_local R _).1)]
  simp only [MatrixFactor.column, Finset.mul_sum, Finset.sum_mul, Function.comp_id, id_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrArg Subtype.val (kernel_sandwich hx (multiplier s g i))
  change (majorana x).val * (kernelRep R _).val * (majorana x).val =
    (kernelRep R _).val * (phase _).val at h
  rw [mul_assoc, mul_assoc (kernelRep R _).val, (m.comm _ _ _ (majorana_mem hx)).eq,
    ← mul_assoc (kernelRep R _).val,← mul_assoc,← mul_assoc,h]
  rfl

include hx in
theorem regular_twist (g : G) :
    (majoranaTwist (regularRep s m he) x g).val =
      m.column id (fun b ↦ phase (bitSign (multiplier s g⁻¹ b))) := by
  rw [majoranaTwist,act,← map_inv,mul_assoc,mul_assoc,← mul_assoc (majorana x)]
  change (regularRep s m he g).val * ((majorana x).val *
    (regularRep s m he g⁻¹).val * (majorana x).val) = _
  rw [regular_sandwich s he m hx,← mul_assoc,map_inv]
  exact (congrArg (· * m.column id (fun b ↦ phase (bitSign (multiplier s g⁻¹ b))))
    (regularRep s m he g).property.2).trans (one_mul _)

include hx in
theorem regular_spinTwist {z : Address} (hz : z ∉ R.2) (σ : B ≃ Fin (level z + 1)) :
    SpinTwist (regularRep s (labelFactor hz σ) he) x z := by
  intro g
  let m := labelFactor hz σ
  constructor
  · rw [regular_twist s he m hx]
    exact m.column_mem (T := localAlg (∅,{z}))
      (fun i j ↦ spin_mem (x := z) (by simp) (σ i) (σ j)) _ _ (fun _ ↦ (phase_local _ _).1)
  · rw [regular_twist s he m hx]
    exact m.column_even (fun i j ↦ grade_spin z (σ i) (σ j)) _ _
      (fun _ ↦ (phase_local R _).2)

end Register
end Onsiteability
