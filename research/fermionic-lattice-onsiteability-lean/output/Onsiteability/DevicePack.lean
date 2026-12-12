import Onsiteability.RecodeAction

/-!
# Packing a second bosonic factor while retaining all old addresses

In an intermediate presentation, the extra boson has tag two. The fresh
fermion modes follow the old modes at tag one. A swap of exactly equal
bosonic factors changes this to the single allowed device. No physical
address has a nonzero tag.
-/

noncomputable section
namespace Onsiteability.Pack

def label (d : ℕ) (x : Site) : Address := (x,2,d-1)
def mode (a : Device) (x : Site) (i : ℕ) : Address := (x,1,a.modes+i)

def add (a : Device) (m d : ℕ) (x : Site) : Region :=
  ((Finset.range m).image (mode a x),{label d x})

def bigger (a : Device) (m d : ℕ) : Device :=
  ⟨a.modes + m,(a.levels+1) * d - 1⟩

def input (a : Device) (d : ℕ) (x : Site) : Region := (∅,{(x,1,a.levels),label d x})
def output (a : Device) (d : ℕ) (x : Site) : Region := (∅,{(x,1,(a.levels+1)*d-1)})

variable {d : ℕ} (a : Device) (m : ℕ) (x : Site)

theorem size (hd : 0 < d) :
    (bigger a m d).dim = a.dim * 2^m * d := by
  rw [bigger,Device.dim,Device.dim,Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hd),pow_add]
  ac_rfl

theorem size_boson (hd : 0 < d) : states (input a d x) = states (output a d x) := by
  simp [states_eq,input,output,level,label,Nat.sub_add_cancel hd,
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a.levels) hd)]

theorem disjoint_boson (hd : 1 < d) : Disjoint (input a d x) (output a d x) := by
  have ht : a.levels + 1 < (a.levels+1)*d := by
    simpa using Nat.mul_lt_mul_of_pos_left hd (Nat.succ_pos a.levels)
  simp [input,output,Prod.disjoint_iff,label]
  omega

theorem local_change (hd : 1 < d) :
    ∃ w : U, LocalEven (input a d x ⊔ output a d x) w ∧ w*w = 1 ∧
      Carries w (input a d x) (output a d x) ∧ Carries w (output a d x) (input a d x) :=
  exchange_boson rfl rfl (disjoint_boson a x hd) (size_boson a x (by omega))

theorem located_boson (d : ℕ) : Located (· = x) (input a d x ⊔ output a d x) := by
  simp [Located,input,output,label]

theorem located_add (d : ℕ) : Located (· = x) (add a m d x) := by
  refine ⟨fun z hz ↦ ?_,fun z hz ↦ ?_⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    rfl
  · rw [Finset.mem_singleton.mp hz]
    rfl

theorem disjoint_add (d : ℕ) : Disjoint (a.region x 1) (add a m d x) := by
  refine Prod.disjoint_iff.mpr ⟨Finset.disjoint_left.mpr ?_,by simp [Device.region,add,label]⟩
  intro z hz hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
  have hj : a.modes + j = i := congrArg (fun y : Address ↦ y.2.2) he
  have := Finset.mem_range.mp hi
  omega

theorem modes (d : ℕ) :
    ((a.region x 1) ⊔ add a m d x).1 = ((bigger a m d).region x 1).1 := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
        ((Finset.mem_range.mp hi).trans_le (Nat.le_add_right ..)),rfl⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨a.modes+i,Finset.mem_range.mpr
        (Nat.add_lt_add_left (Finset.mem_range.mp hi) _),rfl⟩
  · intro hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have ht : i < a.modes + m := Finset.mem_range.mp hi
    by_cases he : i < a.modes
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr he,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i-a.modes,Finset.mem_range.mpr
        (by omega),by simp [mode,Nat.add_sub_of_le (Nat.le_of_not_gt he)]⟩)

theorem pack_aux {w : U} (hw : BosonChange w) (d : ℕ)
    (hf : Carries w (input a d x) (output a d x))
    (hb : Carries w (output a d x) (input a d x)) :
    Carries w (a.region x 1 ⊔ add a m d x) ((bigger a m d).region x 1) ∧
    Carries w ((bigger a m d).region x 1) (a.region x 1 ⊔ add a m d x) := by
  let M : Region := (((bigger a m d).region x 1).1,∅)
  have hi : a.region x 1 ⊔ add a m d x = M ⊔ input a d x := by
    apply Prod.ext
    · simpa [M,input] using modes a m x d
    · simp [Device.region,add,M,input]
  have ho : (bigger a m d).region x 1 = M ⊔ output a d x := by
    ext <;> simp [M,Device.region,output,bigger]
  have hm : Carries w M M := Carries.fixed (hw.fixes_fermion rfl)
  rw [hi,ho]
  exact ⟨hm.sup hf,hm.sup hb⟩

end Onsiteability.Pack
