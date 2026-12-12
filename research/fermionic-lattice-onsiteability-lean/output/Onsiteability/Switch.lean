import Onsiteability.FactorParity

/-!
# Controlled sign for two commuting symmetries

The value on a joint eigenspace is minus one exactly on the two negative
eigenspaces together. We work in the ambient ring to keep track of parity.
-/

noncomputable section
namespace Onsiteability.Cut

structure Switch (s t : U) : Prop where
  first : s*s = 1
  second : t*t = 1
  comm : Commute s t

theorem symmetric_star {s : U} (hs : s*s = 1) : star s.val = s.val :=
  congrArg Subtype.val (show s⁻¹ = s from inv_eq_of_mul_eq_one_right hs)

theorem val_square {s : U} (hs : s*s = 1) : s.val * s.val = 1 :=
  congrArg (fun x : U ↦ x.val) hs

theorem commute_val {s t : U} (h : Commute s t) : Commute s.val t.val :=
  congrArg (fun x : U ↦ x.val) h.eq

namespace Switch

variable {s t : U} (h : Switch s t)

def raw (s t : U) : Op := 1 + s.val + t.val - s.val*t.val

include h in
theorem swap : raw s t = raw t s := by
  rw [raw,raw,(commute_val h.comm).eq,add_right_comm]

include h in
theorem star_raw : star (raw s t) = raw s t := by
  rw [raw,star_sub,star_add,star_add,star_one,star_mul,symmetric_star h.first,
    symmetric_star h.second,(commute_val h.comm).eq]

include h in
theorem raw_sq : raw s t * raw s t = (4:ℂ) • (1:Op) := by
  have a := val_square h.first
  have b := val_square h.second
  have c := (commute_val h.comm).eq
  have e : t.val*s.val*s.val = t.val := by rw [mul_assoc,a,mul_one]
  have f : t.val*s.val*t.val = s.val := by rw [← c,mul_assoc,b,mul_one]
  have eq : (4:ℂ) • (1:Op) = 1+1+1+1 := by
    rw [show (4:ℂ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
  rw [eq,raw]
  simp only [sub_mul,add_mul,mul_sub,mul_add,one_mul,mul_one,← mul_assoc,a,b,e,f,c]
  abel

def gate (h : Switch s t) : U :=
  ⟨(2:ℂ)⁻¹ • raw s t,by
    rw [Unitary.mem_iff,star_smul,h.star_raw,show star (2:ℂ)⁻¹ = (2:ℂ)⁻¹ by simp,
      smul_mul_assoc,mul_smul_comm,h.raw_sq,smul_smul,smul_smul,
      show (2:ℂ)⁻¹ * (2:ℂ)⁻¹ * 4 = 1 by norm_num,one_smul]
    exact ⟨rfl,rfl⟩⟩

theorem square : h.gate*h.gate = 1 := by
  apply Subtype.ext
  change ((2:ℂ)⁻¹ • raw s t) * ((2:ℂ)⁻¹ • raw s t) = 1
  rw [smul_mul_assoc,mul_smul_comm,h.raw_sq,smul_smul,smul_smul,
    show (2:ℂ)⁻¹ * (2:ℂ)⁻¹ * 4 = 1 by norm_num,one_smul]

theorem mem {C : Algebra} (hs : s.val ∈ C) (ht : t.val ∈ C) : h.gate.val ∈ C :=
  C.smul_mem (sub_mem (add_mem (add_mem (one_mem C) hs) ht) (mul_mem hs ht)) _

include h in
theorem flipped : Switch t s := ⟨h.second,h.first,h.comm.symm⟩

theorem flip_gate : h.flipped.gate = h.gate :=
  Subtype.ext (congrArg ((2:ℂ)⁻¹ • ·) h.swap.symm)

end Switch
end Onsiteability.Cut
