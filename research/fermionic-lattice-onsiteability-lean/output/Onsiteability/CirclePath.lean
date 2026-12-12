import Onsiteability.CircleMesh

/-! # Disjoint gate carriers and a path of bounded blocks -/

noncomputable section
namespace Onsiteability.CircleNet.Mesh
open Cut

variable {s p : CircleNet} {w : ℝ} {r : ℕ} (m : Mesh p w)

def cuts (s : CircleNet) := (List.range m.count).map (fun i ↦ s.layout p w (m.point i))

theorem path (h : s.Padding p w r) : Path (s.joined p) 0 r m.pieces := by
  have up := m.upper
  have lo := m.lower
  have re := m.step
  refine ⟨?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem (fun {i j} _ hj hij ↦ ?_)
    exact p.slice_disjoint (m.mono hij)
      ((m.mono (List.mem_range.mp hj)).trans (m.last.le.trans (le_add_of_nonneg_left (m.nonneg i))))
  · rw [pieces,List.isChain_map,List.isChain_range]
    intro i _
    change Small 0 r (m.piece i ∪ m.piece (i+1))
    rw [piece,piece,p.slice_split (m.mono (Nat.le_succ i)) (m.mono (Nat.le_succ (i+1)))]
    apply h.small
    rw [m.next (i+1),m.next i]
    linarith
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact h.has_mode (by rw [m.next]; linarith)
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact h.small _ _ (by rw [m.next]; linarith)

theorem spaced (s : CircleNet) : Spaced (m.cuts s) := by
  apply List.pairwise_map.mpr
  refine List.pairwise_lt_range.imp_of_mem (fun {i j} _ hj hij ↦ ?_)
  have lo := m.lower
  have re := m.step
  have a := m.gap hij
  have b := m.bound (List.mem_range.mp hj)
  change Disjoint (p.slice (m.point i-w) (m.point i+w)) (p.slice (m.point j-w) (m.point j+w))
  exact p.slice_disjoint (by linarith) (by linarith [m.nonneg i])

theorem at_cut (s : CircleNet) {i : ℕ} (hi : i < m.count) :
    s.layout p w (m.point i) ∈ m.cuts s :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem at_next (h : s.Padding p w r) {i : ℕ} (hi : i < m.count) :
    s.layout p w (m.point (i+1)) ∈ m.cuts s := by
  rcases Nat.eq_or_lt_of_le hi with e|e
  · rw [show i+1 = m.count from e,m.last,← h.period,h.period_layout,← m.zero]
    exact m.at_cut s m.positive
  · exact m.at_cut s e

theorem all_valid {u : U} (h : s.Padding p w r) (hu : s.Range u w) (t : s.Tests w u) :
    ∀ c ∈ m.cuts s, c.Valid u s.whole (s.joined p) p.active 0 r := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact h.valid hu m.step.le (m.wide.trans h.period.ge) t _

end Onsiteability.CircleNet.Mesh
