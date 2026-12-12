import PaperLib.Order.MobiusInversion.SubsetInclusion
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

/-!
# Finite interactions and their single-site differences

Möbius inversion uses the integer action on an arbitrary additive group.
In particular phases are never lifted to real logarithms. A vanishing
mixed difference removes every term containing those two sites.
-/

noncomputable section
namespace Onsiteability.Interaction
open Finset

variable {T A : Type} [AddCommGroup A]

def coefficient (F : Finset T → A) (s : Finset T) : A :=
  ∑ u ∈ s.powerset, (-1 : ℤ) ^ (s.card + u.card) • F u

def Expands (F c : Finset T → A) : Prop :=
  ∀ s, F s = ∑ u ∈ s.powerset, c u

theorem expansion (F : Finset T → A) : Expands F (coefficient F) :=
  (Finset.sum_powerset_mobius_iff (R := ℤ) _ _).mpr fun _ ↦ rfl

theorem Expands.unique {F c : Finset T → A} (h : Expands F c) (s : Finset T) :
    c s = coefficient F s :=
  (Finset.sum_powerset_mobius_iff (R := ℤ) c F).mp h s

variable [DecidableEq T]

def mark (i : T) (c : Finset T → A) (u : Finset T) := if i ∈ u then c u else 0

def difference (i : T) (F : Finset T → A) (s : Finset T) := F s - F (s.erase i)

theorem Expands.difference {F c : Finset T → A} (h : Expands F c) (i : T) :
    Expands (difference i F) (mark i c) := by
  intro s
  have he : (s.erase i).powerset = s.powerset.filter (fun u ↦ i ∉ u) := by
    ext u
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · intro h
      exact ⟨h.trans (erase_subset ..),fun hi ↦ notMem_erase _ _ (h hi)⟩
    · rintro ⟨hu,hn⟩ x hx
      exact mem_erase.mpr ⟨fun e ↦ hn (e ▸ hx),hu hx⟩
  rw [Interaction.difference,h,h,he,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun u _ ↦ by by_cases h : i ∈ u <;> simp [h,mark]

theorem off_pair (F : Finset T → A) {i j : T}
    (h : ∀ s, difference i F s = difference i F (s.erase j))
    {u : Finset T} (hi : i ∈ u) (hj : j ∈ u) : coefficient F u = 0 := by
  have hh := (((expansion F).difference i).difference j).unique u
  have hz : difference j (difference i F) = 0 := by
    funext s
    exact sub_eq_zero.mpr (h s)
  rw [hz] at hh
  simpa [mark,hi,hj,coefficient] using hh

variable [Fintype T]

theorem sum_difference (F : Finset T → A) (i : T) (s : Finset T) :
    difference i F s =
      ∑ u ∈ (univ : Finset T).powerset, if i ∈ u ∧ u ⊆ s then coefficient F u else 0 := by
  have he : s.powerset = (univ : Finset T).powerset.filter (fun u ↦ u ⊆ s) := by
    ext u
    simp
  rw [((expansion F).difference i) s,he,sum_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases h : u ⊆ s <;> simp [h,mark]

/-- An interval of possible predecessors is associated to each site.
The order only has to be unambiguous on sets with nonzero coefficient. -/
theorem recover (F : Finset T → A) (past : T → Finset T)
    (h : ∀ u : Finset T, u.Nonempty → coefficient F u ≠ 0 →
      ∃! i, i ∈ u ∧ u ⊆ past i) :
    F univ = F ∅ + ∑ i, difference i F (past i) := by
  let S := (univ : Finset T).powerset
  have hu (u : Finset T) :
      (∑ i, if i ∈ u ∧ u ⊆ past i then coefficient F u else 0) =
        if u = ∅ then 0 else coefficient F u := by
    by_cases he : u = ∅
    · subst u
      simp
    by_cases hz : coefficient F u = 0
    · simp [hz]
    obtain ⟨i,hi,hj⟩ := h u (ne_empty_iff_nonempty.mp he) hz
    rw [ite_eq_right he,sum_eq_single i,ite_eq_left hi]
    · exact fun j _ hn ↦ ite_eq_right (fun hj' ↦ hn (hj j hj'))
    · simp
  simp_rw [sum_difference]
  rw [sum_comm,sum_congr rfl (fun i _ ↦ hu i)]
  have hh : F ∅ = coefficient F ∅ := by simpa using expansion F ∅
  rw [expansion F univ,hh]
  change (∑ u ∈ S, coefficient F u) = _ + ∑ u ∈ S, _
  have hs : (∅ : Finset T) ∈ S := by simp [S]
  have he : (∑ u ∈ S, if u = ∅ then 0 else coefficient F u) =
      ∑ u ∈ S.erase ∅, coefficient F u := by
    rw [← Finset.filter_ne',Finset.sum_filter]
    simp only [ne_eq,ite_not]
  rw [he,add_sum_erase _ _ hs]

end Onsiteability.Interaction
