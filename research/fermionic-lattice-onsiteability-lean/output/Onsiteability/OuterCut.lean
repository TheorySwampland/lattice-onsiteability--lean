import Onsiteability.CommonBoson
import Onsiteability.IntervalRetain

/-!
# A canonical cut independent of all choices of sites and devices

Keep all sites up to the original outer radius. Only the original
collar receives the common devices, even at larger working bounds.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

def outerCut (D : Disk) (r n : ℕ) : Cut :=
  ⟨D.outer r,fun x ↦ if x ∈ D.collar r then some (CommonDevice.device r n) else none⟩

def outerBound (r n : ℕ) := max (beltBound r) (CommonDevice.device r n).dim

namespace CommonDevice
variable {D : Disk} {d : Cut} {r R n : ℕ} {x : Site}

theorem outer_le (h : outerBound r n ≤ R) : r ≤ R := by
  have b := (beltBound_clearance (r := r) ((le_max_left _ _).trans h)).2
  omega

theorem valid (h : outerBound r n ≤ R) : (outerCut D r n).Valid D R := by
  have le := outer_le h
  have t : -(R:ℝ) ≤ (r:ℝ) := (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  refine ⟨D.mono t, D.mono (by exact_mod_cast le),?_⟩
  intro y _ a eq
  change (if y ∈ D.collar r then some (device r n) else none) = some a at eq
  split at eq
  · cases eq
    exact (le_max_right _ _).trans h
  · cases eq

theorem outer_net (h : r ≤ R) (n : ℕ) (c : Cell) (x : Site) :
    (outerCut D r n).net D R c x =
      c.net x ⊔ if x ∈ D.collar r then (device r n).region x 1 else ⊥ := by
  by_cases e : x ∈ D.collar r
  · have k : x ∈ (outerCut D r n).belt D R :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp e).1,Disk.collar_mono h e⟩
    rw [Cut.net,ite_eq_left k,ite_eq_left e]
    simp [outerCut,e]
  · simp [Cut.net,outerCut,e]

/-- Ignore the stored values outside the active original belt. -/
def old (d : Cut) (D : Disk) (r : ℕ) (x : Site) : Option Device :=
  if x ∈ d.belt D r then d.pad x else none

def base (d : Cut) (D : Disk) (r : ℕ) (x : Site) : Device :=
  (old d D r x).getD trivial

theorem base_bound (h : d.Valid D r) (x : Site) : (base d D r x).dim ≤ r+1 := by
  unfold base old
  split
  · next hx =>
    cases e : d.pad x with
    | none => simp [trivial,Device.dim]
    | some a => exact (h.2.2 x hx a e).trans (Nat.le_succ _)
  · simp [trivial,Device.dim]

theorem old_net (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : Site) :
    d.net D r c x = c.net x ⊔ (old d D r x).elim ⊥ (fun a ↦ a.region x 1) := by
  unfold Cut.net old
  split <;> rfl

theorem core (h : d.Valid D r) (hx : x ∈ D.outer r) (hk : x ∉ D.collar r) : x ∈ d.inside :=
  h.1 (by by_contra t; exact hk (Finset.mem_sdiff.mpr ⟨hx,t⟩))

end CommonDevice
end Onsiteability
