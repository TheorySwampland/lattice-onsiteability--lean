import Onsiteability.BinaryRule
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Exact signs for an ordered product of fermion bilinears

A binary bilinear form records the prescribed order of each intersecting
pair of gates as well as the squares on the diagonal. Store an edge field
along with the unitary which implements it. Multiplication inserts exactly
the sign of this bilinear form, so the corrected elementary gates commute.
-/

noncomputable section
namespace Onsiteability.SignWord
open Density.Texture

/-- The concrete scalar operator corresponding to a binary sign. -/
def sg (a : F₂) : U := phase (sign a).toMul

@[simp] theorem sg_zero : sg 0 = 1 := by simp [sg]
@[simp] theorem sg_one : sg 1 = -1 := phase_negative

theorem sg_add (a b : F₂) : sg (a+b) = sg a * sg b := by
  rw [sg,map_add,toMul_add,map_mul]
  rfl

theorem sg_comm (a : F₂) (u : U) : Commute (sg a) u := phase_central _ _

@[simp] theorem sg_sq (a : F₂) : sg a * sg a = 1 := by rw [← sg_add,bit_plus,sg_zero]

theorem sg_pair (a b : F₂) (u v : U) :
    sg a * u * (sg b * v) = sg (a+b) * (u*v) := by
  rw [sg_add,interchange (sg_comm b u).symm]

theorem sg_move (a : F₂) (u v : U) : u * (sg a * v) = sg a * (u*v) := by
  rw [← mul_assoc,(sg_comm a u).symm.eq,mul_assoc]

theorem cases_bit (x : F₂) : x = 0 ∨ x = 1 := bit_cases (Multiplicative.ofAdd x)

abbrev Form (ι : Type) := (ι → F₂) →+ (ι → F₂) →+ F₂

variable {ι : Type}

/-- The operator multiplication modified by the sign of K. -/
@[ext] structure Signed (K : Form ι) where
  bits : ι → F₂
  op : U

namespace Signed
variable {K : Form ι}

instance : One (Signed K) := ⟨⟨0,1⟩⟩
instance : Mul (Signed K) :=
  ⟨fun a b ↦ ⟨a.bits+b.bits,sg (K a.bits b.bits) * (a.op*b.op)⟩⟩

@[simp] theorem bits_one : (1 : Signed K).bits = 0 := rfl
@[simp] theorem op_one : (1 : Signed K).op = 1 := rfl
@[simp] theorem bits_mul (a b : Signed K) : (a*b).bits = a.bits+b.bits := rfl
theorem op_mul (a b : Signed K) :
    (a*b).op = sg (K a.bits b.bits) * (a.op*b.op) := rfl

instance : Monoid (Signed K) where
  one_mul a := by apply Signed.ext <;> simp [op_mul]
  mul_one a := by apply Signed.ext <;> simp [op_mul]
  mul_assoc a b c := by
    apply Signed.ext
    · simp only [bits_mul,add_assoc]
    · simp only [op_mul,bits_mul,map_add,AddMonoidHom.add_apply]
      rw [mul_assoc (sg _),mul_assoc a.op,sg_move _ a.op,← mul_assoc (sg _) (sg _),
        ← mul_assoc (sg _) (sg _),← sg_add,← sg_add]
      congr 2
      abel

end Signed

variable (K : Form ι) (u : ι → U) [DecidableEq ι]

def atom (i : ι) : ι → F₂ := Pi.single i 1

/-- Local data only. There is no identity for a product of several gates
in these hypotheses. -/
def Relations : Prop :=
  (∀ i, u i * u i = sg (K (atom i) (atom i))) ∧
  ∀ i j, u i * u j = sg (K (atom i) (atom j) + K (atom j) (atom i)) * (u j * u i)

def letter (i : ι) (t : F₂) : Signed K :=
  ⟨Pi.single i t,parityPower (u i) (Multiplicative.ofAdd t)⟩

@[simp] theorem letter_zero (i : ι) : letter K u i 0 = 1 := by
  apply Signed.ext
  · exact Pi.single_zero _
  · exact parityPower_one (u i)

theorem letter_one (i : ι) : letter K u i 1 = ⟨atom i,u i⟩ := rfl

variable {K u}

theorem Relations.letter_square (h : Relations K u) (i : ι) :
    letter K u i 1 * letter K u i 1 = 1 := by
  apply Signed.ext
  · funext j
    exact bit_plus _
  · change sg (K (atom i) (atom i)) * (u i*u i) = 1
    rw [h.1,sg_sq]

theorem Relations.letter_add (h : Relations K u) (i : ι) (a b : F₂) :
    letter K u i (a+b) = letter K u i a * letter K u i b := by
  rcases cases_bit a with rfl | rfl <;> rcases cases_bit b with rfl | rfl <;>
    simp [bit_plus,h.letter_square]

theorem Relations.commute (h : Relations K u) (i j : ι) (a b : F₂) :
    Commute (letter K u i a) (letter K u j b) := by
  rcases cases_bit a with rfl | rfl
  · rw [letter_zero]
    exact Commute.one_left _
  rcases cases_bit b with rfl | rfl
  · rw [letter_zero]
    exact Commute.one_right _
  apply Signed.ext
  · exact add_comm _ _
  · change sg (K (atom i) (atom j)) * (u i*u j) = sg (K (atom j) (atom i)) * (u j*u i)
    rw [h.2 i j,sg_add,← mul_assoc (sg _) (sg _ * sg _),← mul_assoc (sg _) (sg _),sg_sq,one_mul]

end Onsiteability.SignWord
