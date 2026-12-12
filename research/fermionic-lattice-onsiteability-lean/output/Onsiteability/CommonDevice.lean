import Onsiteability.DevicePack
import Onsiteability.WiderCut
import Mathlib.Data.Nat.Factorial.Basic

/-!
# A single device for all possible input factors at a given bound

The number n is the dimension of the fresh quotient label. The
factorial gives a common multiple of all allowed bosonic dimensions.
The extra factor two keeps the output label distinct from every input.
-/

noncomputable section
namespace Onsiteability.CommonDevice

def size (r n : ℕ) := (r+1).factorial * 2 * n
def device (r n : ℕ) : Device := ⟨r+1,size r n - 1⟩
def extra (r : ℕ) (a : Device) := ((r+1).factorial / (a.levels+1)) * 2
def tail (r : ℕ) (a : Device) := (r+1) - a.modes
def trivial : Device := ⟨0,0⟩

variable {a : Device} {r n : ℕ}

theorem modes_le (h : a.dim ≤ r+1) : a.modes ≤ r+1 := by
  have m : 2^a.modes ≤ a.dim := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact (Nat.lt_two_pow_self.le).trans (m.trans h)

theorem label_le (h : a.dim ≤ r+1) : a.levels+1 ≤ r+1 :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a.modes)).trans h

theorem size_pos (r : ℕ) (hn : 0 < n) : 0 < size r n :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (by decide)) hn

theorem factor (h : a.dim ≤ r+1) (n : ℕ) :
    (a.levels+1) * extra r a * n = size r n := by
  have t := Nat.dvd_factorial (Nat.succ_pos _) (label_le h)
  rw [extra,← mul_assoc,Nat.mul_div_cancel' t]
  rfl

theorem extra_gt (h : a.dim ≤ r+1) : 1 < extra r a := by
  have t : 0 < (r+1).factorial / (a.levels+1) := by
    have m := Nat.dvd_factorial (Nat.succ_pos _) (label_le h)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) m) (Nat.succ_pos _)
  unfold extra
  omega

theorem fresh (h : a.dim ≤ r+1) (hn : 0 < n) : a.levels < (device r n).levels := by
  have m := Nat.mul_lt_mul_of_pos_left (extra_gt h) (Nat.succ_pos a.levels)
  rw [mul_one] at m
  have v := m.trans_le (Nat.le_mul_of_pos_right _ hn)
  rw [factor h] at v
  change a.levels < size r n - 1
  omega

theorem modes (h : a.dim ≤ r+1) (n : ℕ) (x : Site) :
    ((a.region x 1) ⊔ Pack.add a (tail r a) (extra r a) x).1 =
      ((device r n).region x 1).1 := by
  rw [Pack.modes]
  simp only [Device.region,Pack.bigger,device,tail,Nat.add_sub_of_le (modes_le h)]

end Onsiteability.CommonDevice
