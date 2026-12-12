import Onsiteability.BeltGeometry
import Onsiteability.SlotPath

/-!
# From the original arclength test to an exact four-layer circuit

The allowed propagation bound here covers three disk maps and a parity.
The only new registers occupy the six-unit band just inside the old core.
They are unchanged by the target operator.
-/

noncomputable section
namespace Onsiteability.Cut

variable {D : Disk} {r m : ℕ} {d : Cut} {c : Cell} {u : U}

theorem width_large (h : D.Large r) : 16 * beltWidth r ≤ D.circumference := by
  unfold beltWidth
  linarith [h.long,buffer_pos r]

theorem belt_range (hd : D.Large r)
    (hu : LocalEven ((d.belt D r).sup (d.net D r c)) u)
    (hm : m ≤ 6*(r+1)^2)
    (h₁ : Spreads (d.net D r c) (d.belt D r) m u)
    (h₂ : Spreads (d.net D r c) (d.belt D r) m u⁻¹) :
    (d.circle c hd).Range u (beltWidth r) := by
  have he : 8*(m:ℝ) ≤ beltWidth r := by
    have a : (m:ℝ) ≤ 6*((r:ℝ)+1)^2 := by exact_mod_cast hm
    unfold beltWidth buffer
    linarith [sq_nonneg ((r:ℝ)+1)]
  have g := d.geometric c D r
  have s := d.circle_step c hd m
  exact ⟨preserves_even hu.2,s.propagate he g hu h₁,s.propagate he g hu.inv h₂⟩

theorem belt_tests (hd : D.Large r)
    (hu : u.val ∈ localAlg ((d.belt D r).sup (d.net D r c)))
    (h : (d.circle c hd).Range u (beltWidth r)) (t : d.IndexOne D r c u) :
    (d.circle c hd).Tests (beltWidth r) u := by
  let s := d.circle c hd
  have p : 0 ≤ beltWidth r := by linarith [width_min r]
  have b : 16*beltWidth r ≤ s.period := width_large hd
  have e : buffer r = 2*beltWidth r := by unfold beltWidth; ring
  intro x
  have a := d.circle_arc c hd (x-buffer r) (buffer r)
  rw [sub_add_cancel] at a
  have test : IndexOneAt s.whole (s.arc (x-buffer r) x) (s.arc x (x+buffer r)) u := by
    unfold s
    rw [a,d.circle_arc]
    exact t x
  have h₁ := (h.test hu p (by linarith : x-buffer r+2*beltWidth r ≤ x)
    (by linarith : x+2*beltWidth r ≤ x+buffer r)
    (by change _ ≤ _ + s.period; linarith)).mp test
  exact (h.test hu p (by linarith) (by linarith) (by change _ ≤ _ + s.period; linarith)).mpr h₁

/-- An actual collar circuit, even on every individual gate. B is the
quotient used for the regular spectator. The unitaries and radii are
uniformly placed irrespective of the initial number of physical modes. -/
theorem normal_form (B : Type) (hd : D.Large r) (hv : d.Valid D r)
    (hu : LocalEven ((d.belt D r).sup (d.net D r c)) u)
    (hm : m ≤ 6*(r+1)^2)
    (h₁ : Spreads (d.net D r c) (d.belt D r) m u)
    (h₂ : Spreads (d.net D r c) (d.belt D r) m u⁻¹)
    (t : d.IndexOne D r c u) :
    ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (d.net D r c ⊔ RegularNet.partialNet B (innerBand D r))
        (d.belt D (r+6)) 0 (beltBound r) C ∧ value C = u := by
  have h := belt_range hd hu hm h₁ h₂
  have w : 0 < beltWidth r := by linarith [width_min r]
  obtain ⟨C,sz,v,e⟩ := CircleNet.normal_form (d.interior_padding B c hd)
    w (width_large hd) (belt_bound_ge r) hu h (belt_tests hd hu.1 h t)
  have sub : d.wide D r ⊆ d.belt D (r+6) := by
    intro i hi
    refine Finset.mem_inter.mpr ⟨?_,d.wide_sub D r hi⟩
    rcases Finset.mem_union.mp hi with h | h
    · exact (Finset.mem_inter.mp h).1
    · exact hv.1 (Finset.mem_sdiff.mp h).1
  refine ⟨C,sz,?_,e⟩
  apply ValidCircuit.enlarge _ (Finset.coe_subset.mpr sub)
  refine ValidCircuit.grow ?_ v
  intro i _
  change (if i ∈ d.belt D r then d.net D r c i else ⊥) ⊔ _ ≤
    d.net D r c i ⊔ RegularNet.partialNet B (innerBand D r) i
  split
  · exact le_rfl
  · exact sup_le_sup_right bot_le _

end Onsiteability.Cut
