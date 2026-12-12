import Onsiteability.OuterCut

/-!
# Missing physical sites and missing auxiliary slots

The retained registers are masked outside the old cut. If no old
device is present the level-zero dummy register belongs entirely to
the supplement. No mode of a present device is counted twice.
-/

noncomputable section
namespace Onsiteability.CommonDevice
open scoped Classical

def keep (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : Site) : Region :=
  if x ∈ d.inside then d.net D r c x else ⊥

def fill (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : Site) : Region :=
  ((if x ∈ d.inside then ⊥ else c.net x) ⊔
    if old d D r x = none then trivial.region x 1 else ⊥) ⊔
    Pack.add (base d D r x) (tail r (base d D r x)) (extra r (base d D r x)) x

def missing (d : Cut) (D : Disk) (r n : ℕ) (c : Cell) (x : Site) : Region :=
  if x ∈ D.collar r then fill d D r c x ⊔ (∅,{label n x}) else ⊥

def raw (d : Cut) (D : Disk) (r n : ℕ) (c : Cell) := keep d D r c ⊔ missing d D r n c

variable {D : Disk} {d : Cut} {r : ℕ} {x : Site}

theorem no_device (hx : x ∉ d.inside) (D : Disk) (r : ℕ) : old d D r x = none := by
  simp [old,Cut.belt,hx]

theorem raw_belt (hx : x ∈ D.collar r) (d : Cut) (n : ℕ) (c : Cell) :
    raw d D r n c x = c.net x ⊔ full r n (base d D r x) x := by
  rw [raw,Pi.sup_apply,missing,ite_eq_left hx,keep,old_net,fill,full]
  by_cases h : x ∈ d.inside
  · cases e : old d D r x <;> simp [base,h,e,sup_assoc]
  · simp [base,h,no_device h,sup_assoc]

theorem raw_core (hd : d.Valid D r) (hx : x ∈ D.outer r) (hk : x ∉ D.collar r)
    (n : ℕ) (c : Cell) : raw d D r n c x = c.net x := by
  have h := core hd hx hk
  simp [raw,keep,missing,h,hk,Cut.net,Cut.belt]

theorem label_free (d : Cut) (D : Disk) (r n : ℕ) (c : Cell) (x : Site) :
    label n x ∉ (fill d D r c x).2 := by
  unfold fill
  split <;> split <;> simp [trivial,Device.region,Pack.add,Cell.net,label,Pack.label]

theorem apart_add (a : Device) (c : Cell) (r : ℕ) (x : Site) :
    Disjoint (c.net x) (Pack.add a (tail r a) (extra r a) x) := by
  simp [Cell.net,Device.region,Pack.add,Pack.label,Prod.disjoint_iff]
  exact Finset.disjoint_left.mpr fun y hy hz ↦ by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    simp [Pack.mode] at hz

theorem apart_missing (d : Cut) (D : Disk) (r n : ℕ) (c : Cell) (x : Site) :
    Disjoint (keep d D r c x) (missing d D r n c x) := by
  by_cases h : x ∈ d.inside
  · rw [keep,ite_eq_left h,missing]
    split
    · rw [old_net,fill,ite_eq_left h,disjoint_sup_right,disjoint_sup_right]
      cases e : old d D r x
      · simp only [Option.elim_none,base,e,Option.getD_none,sup_bot_eq,ite_true,bot_sup_eq]
        exact ⟨⟨Device.disjoint (i := 0) (j := 1) (c.device x) trivial (Or.inr (by decide)),apart_add _ _ _ _⟩,
          by simp [Cell.net,Device.region,label,Prod.disjoint_iff]⟩
      · next a =>
        simp only [Option.elim_some,base,e,Option.getD_some,reduceCtorEq,ite_false,
          bot_sup_eq,disjoint_bot_right,true_and,disjoint_sup_left]
        exact ⟨⟨apart_add _ _ _ _,Pack.disjoint_add _ _ _ _⟩,
          by simp [Cell.net,Device.region,label,Prod.disjoint_iff]⟩
    · exact disjoint_bot_right
  · rw [keep,ite_eq_right h]
    exact disjoint_bot_left

end Onsiteability.CommonDevice
