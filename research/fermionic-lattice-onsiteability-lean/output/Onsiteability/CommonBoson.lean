import Onsiteability.CommonDevice

/-! # Sitewise bosonic swaps into the common collar device -/

noncomputable section
namespace Onsiteability.CommonDevice

def label (n : ℕ) (x : Site) : Address := (x,3,n-1)
def input (r n : ℕ) (a : Device) (x : Site) : Region :=
  (∅,{(x,1,a.levels),Pack.label (extra r a) x,label n x})
def output (r n : ℕ) (x : Site) : Region := (∅,{(x,1,(device r n).levels)})
def full (r n : ℕ) (a : Device) (x : Site) : Region :=
  a.region x 1 ⊔ Pack.add a (tail r a) (extra r a) x ⊔ (∅,{label n x})

variable {r n : ℕ} {a : Device} (x : Site)

theorem same_size (h : a.dim ≤ r+1) (hn : 0 < n) :
    states (input r n a x) = states (output r n x) := by
  have he : 0 < extra r a := lt_trans (by decide) (extra_gt h)
  simp [states_eq,input,output,level,Pack.label,label,device,Nat.sub_add_cancel he,
    Nat.sub_add_cancel hn,Nat.sub_add_cancel (size_pos r hn),← mul_assoc,factor h]

theorem apart (h : a.dim ≤ r+1) (hn : 0 < n) :
    Disjoint (input r n a x) (output r n x) := by
  simp [input,output,Prod.disjoint_iff,Pack.label,label,(fresh h hn).ne']

theorem exchange (h : a.dim ≤ r+1) (hn : 0 < n) :
    ∃ w : U, LocalEven (input r n a x ⊔ output r n x) w ∧ w*w = 1 ∧
      Carries w (input r n a x) (output r n x) ∧ Carries w (output r n x) (input r n a x) :=
  exchange_boson rfl rfl (apart x h hn) (same_size x h hn)

theorem located (r n : ℕ) (a : Device) :
    Located (· = x) (input r n a x ⊔ output r n x) := by
  simp [Located,input,output,label,Pack.label]

theorem apart_physical (r n : ℕ) (a : Device) (c : Cell) (y : Site) :
    Disjoint (input r n a x ⊔ output r n x) (c.net y) := by
  simp [Cell.net,Device.region,input,output,label,Pack.label,Prod.disjoint_iff]

theorem full_modes (h : a.dim ≤ r+1) (n : ℕ) :
    (full r n a x).1 = ((device r n).region x 1).1 := by
  change ((a.region x 1) ⊔ Pack.add a (tail r a) (extra r a) x).1 ∪ ∅ = _
  rw [Finset.union_empty,modes h]

theorem carries {w : U} (hw : BosonChange w) (h : a.dim ≤ r+1)
    (hf : Carries w (input r n a x) (output r n x))
    (hb : Carries w (output r n x) (input r n a x)) :
    Carries w (full r n a x) ((device r n).region x 1) ∧
    Carries w ((device r n).region x 1) (full r n a x) := by
  let M : Region := (((device r n).region x 1).1,∅)
  have m : Carries w M M := Carries.fixed (hw.fixes_fermion rfl)
  have i : full r n a x = M ⊔ input r n a x := by
    apply Prod.ext
    · simpa [M,input] using full_modes x h n
    · ext y
      simp [M,input,full,Device.region,Pack.add]
  have o : (device r n).region x 1 = M ⊔ output r n x := by
    ext <;> simp [M,output,Device.region]
  rw [i,o]
  exact ⟨m.sup hf,m.sup hb⟩

end Onsiteability.CommonDevice
