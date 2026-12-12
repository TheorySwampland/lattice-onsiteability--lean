import Onsiteability.RegularCollar
import Onsiteability.PairLayer

/-!
# Two paths at the chosen split of the interval

Only sites carrying the extra device are permitted on these paths.
No restriction is imposed on their lengths. Both end caps and both
arenas refer to the same disk cutoff and the same split.
-/

noncomputable section
namespace Onsiteability

variable {L r : ℕ} {n : Site → Region} {S T : Set Site} {C C' : Circuit}

theorem ValidCircuit.enlarge (hc : ValidCircuit n S L r C) (h : S ⊆ T) :
    ValidCircuit n T L r C :=
  ⟨hc.1,fun _ hl ↦ (hc.2 _ hl).enlarge h⟩

theorem ValidCircuit.append_short (hc : ValidCircuit n S L r C) (hc' : ValidCircuit n S L r C')
    (hs : C.length + 2 ≤ r) (hs' : C'.length ≤ 2) :
    ValidCircuit n S L r (C ++ C') := by
  refine ⟨by rw [List.length_append]; exact (Nat.add_le_add_left hs' _).trans hs, fun l hl ↦ ?_⟩
  exact (List.mem_append.mp hl).elim (hc.2 l) (hc'.2 l)

/-- Length of the schedule, separately from the range of each gate. -/
theorem Route.short {i j : Site} (f : Site → Address) (h : Route L r S i j)
    (hf : ∀ a ∈ S, f a ∈ (n a).1) (hr : 2 ≤ r) (b : Bit) :
    ∃ C : Circuit, ValidCircuit n S L r C ∧ C.length ≤ 2 ∧
      value C = parityPower (pairGate (f i) (f j)) b := by
  rcases bit_cases b with rfl | rfl
  · exact ⟨[],by simp [ValidCircuit],by simp,by simp [value]⟩
  obtain ⟨l,d,hl,hd,he⟩ := h.pair_layers f hf
  refine ⟨[l,d],⟨hr,?_⟩,le_rfl,?_⟩
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact hl
    · exact hd.enlarge Set.sdiff_subset
  · simp [value,he]

/-- Purely geometric input for the comparison calculation at one interval. -/
structure SlotPath (d : Cut) (D : Disk) (r : ℕ) (I : Arc) (A : Finset Site) (t : ℝ) where
  i : Site
  j : Site
  k : Site
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k
  start : i ∈ A ∧ i ∈ D.cap r I.start
  finish : k ∈ A ∧ k ∈ D.cap r (I.start + I.length)
  first : Route 0 r ((A : Set Site) ∩ (d.expanded D r I.start t : Set Site)) i j
  last : Route 0 r ((A : Set Site) ∩
    (d.expanded D r (I.start+t) (I.length-t) : Set Site)) j k

namespace SlotPath
open RegularNet
variable {d : Cut} {D : Disk} {I : Arc} {A : Finset Site} {t : ℝ} {c : Cell}
  {B : Type} {p : Collar d D r c} (hp : p.add = partialNet B A)

include hp in
theorem slot_le {i : Site} (hi : i ∈ A) :
    slot B 1 i ≤ p.result.net D r c i := by
  rw [Collar.result,p.net_eq,hp]
  exact le_sup_of_le_right (by simp [partialNet,hi])

include hp in
theorem end_le (hs : A ⊆ d.belt D r) {i : Site} {a : ℝ} (hi : i ∈ A) (hc : i ∈ D.cap r a) :
    slot B 1 i ≤ p.result.endRegion D r c a :=
  Finset.le_sup_of_le (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hs hi)).1,hc⟩)
    (slot_le hp hi)

include hp in
theorem all_le (hs : A ⊆ d.belt D r) {i : Site} (hi : i ∈ A) :
    slot B 1 i ≤ d.inside.sup p.add := by
  apply Finset.le_sup_of_le (Finset.mem_inter.mp (hs hi)).1
  simp [hp,partialNet,hi]

include hp in
theorem along {i j : Site} (u : Route 0 r ((A : Set Site) ∩ S) i j) (hr : 2 ≤ r) (b : Bit) :
    ∃ C : Circuit, ValidCircuit (p.result.net D r c) S 0 r C ∧ C.length ≤ 2 ∧
      value C = parityPower (pairGate (mode 1 i) (mode 1 j)) b := by
  have hf (a : Site) (ha : a ∈ ((A : Set Site) ∩ S)) :
      mode 1 a ∈ (p.result.net D r c a).1 := (slot_le hp ha.1).1 (by simp [slot])
  obtain ⟨C,hc,hd,he⟩ := u.short (mode 1) hf hr b
  exact ⟨C,hc.enlarge Set.inter_subset_right,hd,he⟩

end SlotPath
end Onsiteability
