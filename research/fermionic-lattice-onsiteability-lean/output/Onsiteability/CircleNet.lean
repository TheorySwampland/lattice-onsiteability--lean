import Onsiteability.FourLayers
import Mathlib.Tactic.Linarith

/-!
# Half-open arcs of an actual finite net

The real coordinate is lifted by integer multiples of the period.
No equally spaced columns or positive density of registers is required.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

structure CircleNet where
  n : Site → Region
  separated : Separated n
  active : Finset Site
  coord : Site → ℝ
  period : ℝ
  pos : 0 < period

namespace CircleNet

variable (s : CircleNet) {a b c d : ℝ} {x : Site}

def lift (x : Site) (k : ℤ) := s.coord x + k * s.period

def slice (a b : ℝ) : Finset Site :=
  s.active.filter (fun x ↦ ∃ k : ℤ, a ≤ s.lift x k ∧ s.lift x k < b)

def arc (a b : ℝ) : Region := (s.slice a b).sup s.n

def whole : Region := s.active.sup s.n

theorem mem : x ∈ s.slice a b ↔ x ∈ s.active ∧ ∃ k, a ≤ s.lift x k ∧ s.lift x k < b :=
  Finset.mem_filter

theorem slice_sub (a b : ℝ) : s.slice a b ⊆ s.active := Finset.filter_subset _ _

theorem sub (a b : ℝ) : s.arc a b ≤ s.whole := Finset.sup_mono (s.slice_sub a b)

theorem slice_mono (ac : a ≤ c) (db : d ≤ b) : s.slice c d ⊆ s.slice a b := by
  intro x hx
  obtain ⟨m,k,h,g⟩ := s.mem.mp hx
  exact s.mem.mpr ⟨m,k,ac.trans h,g.trans_le db⟩

theorem mono (ac : a ≤ c) (db : d ≤ b) : s.arc c d ≤ s.arc a b :=
  Finset.sup_mono (s.slice_mono ac db)

theorem slice_split (ab : a ≤ b) (bc : b ≤ c) :
    s.slice a b ∪ s.slice b c = s.slice a c := by
  refine Finset.Subset.antisymm (Finset.union_subset (s.slice_mono le_rfl bc)
    (s.slice_mono ab le_rfl)) (fun x hx ↦ ?_)
  obtain ⟨m,k,h,g⟩ := s.mem.mp hx
  rcases lt_or_ge (s.lift x k) b with e|e
  · exact Finset.mem_union.mpr (Or.inl (s.mem.mpr ⟨m,k,h,e⟩))
  · exact Finset.mem_union.mpr (Or.inr (s.mem.mpr ⟨m,k,e,g⟩))

theorem split (ab : a ≤ b) (bc : b ≤ c) :
    s.arc a b ⊔ s.arc b c = s.arc a c := by
  rw [arc,arc,← Finset.sup_union,s.slice_split ab bc,arc]

theorem slice_disjoint (bc : b ≤ c) (da : d ≤ a + s.period) :
    Disjoint (s.slice a b) (s.slice c d) := by
  refine Finset.disjoint_left.mpr (fun x hx hy ↦ ?_)
  obtain ⟨_,i,hi,gi⟩ := s.mem.mp hx
  obtain ⟨_,j,hj,gj⟩ := s.mem.mp hy
  unfold lift at *
  by_cases h : j ≤ i
  · have e := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ i by exact_mod_cast h) s.pos.le
    linarith
  · have h' : i + 1 ≤ j := by omega
    have e := mul_le_mul_of_nonneg_right (show (i:ℝ) + 1 ≤ j by exact_mod_cast h') s.pos.le
    linarith

theorem disjoint (bc : b ≤ c) (da : d ≤ a + s.period) :
    Disjoint (s.arc a b) (s.arc c d) :=
  Prod.disjoint_iff.mpr (s.separated.on_sets (s.slice_disjoint bc da))

theorem empty (a : ℝ) : s.arc a a = ⊥ := by
  have e : s.slice a a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro x hx
    obtain ⟨_,k,h,g⟩ := s.mem.mp hx
    exact g.not_ge h)
  rw [arc,e,Finset.sup_empty]

def Expands (u : U) (w : ℝ) : Prop :=
  ∀ a b, a ≤ b → Carries u (s.arc a b) (s.arc (a-w) (b+w))

structure Range (u : U) (w : ℝ) : Prop where
  preserves : Cut.Preserves u
  forward : s.Expands u w
  backward : s.Expands u⁻¹ w

end CircleNet
end Onsiteability
