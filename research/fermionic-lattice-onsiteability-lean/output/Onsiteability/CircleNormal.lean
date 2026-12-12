import Onsiteability.CirclePath

/-!
# Uniform four-layer normal form on a real-coordinate finite circle

Only the propagation, window tests and physical size and mode conditions
remain. The proof chooses the cuts and verifies the entire layout.
-/

noncomputable section
namespace Onsiteability.CircleNet
open Cut

variable {s p : CircleNet} {w : ℝ} {r : ℕ} {u : U}

namespace Mesh
variable (m : Mesh p w)

theorem away {i j : ℕ} (hi : i < m.count) (hj : j < m.count) :
    Disjoint (p.slice (m.point j-w) (m.point j+w))
      (p.slice (m.point i+w) (m.point (i+1)-w)) := by
  rcases le_or_gt j i with h|h
  · exact p.slice_disjoint (by linarith [m.mono h])
      (by linarith [m.next i,m.bound hi,m.nonneg j])
  · exact (p.slice_disjoint (by linarith [m.next i,m.gap h] : m.point (i+1)-w ≤ m.point j-w)
      (by linarith [m.nonneg i,m.bound hj,m.width_pos] : m.point j+w ≤ m.point i+w+p.period)).symm

theorem middle_free (h : s.Padding p w r) {i : ℕ} (hi : i < m.count) :
    Avoids (m.cuts s) (s.arc (m.point i+w) (m.point (i+1)-w) ⊔
      p.arc (m.point i+w) (m.point (i+1)-w)) := by
  intro d hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
  rw [h.full m.step.le,← h.join]
  exact Prod.disjoint_iff.mpr (h.separate.on_sets (m.away hi (List.mem_range.mp hj)))

theorem between (h : s.Padding p w r) (hu : s.Range u w) :
    ∀ c ∈ m.pieces, Between (s.joined p) s.whole u (m.cuts s) c := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  have a := List.mem_range.mp hi
  have l : m.point i + 2*w ≤ m.point (i+1) := by rw [m.next]; linarith [m.lower,m.step]
  have k : m.point (i+1)+6*w ≤ m.point i+s.period := by
    rw [m.next,h.period]
    linarith [m.wide,m.upper,m.step]
  refine ⟨_,m.at_cut s a,_,m.at_next h a,_,_,_,hu.segment m.step.le l k,
    s.middle_split m.step.le l,?_,h.fresh.mono_right (p.sub _ _),m.middle_free h a⟩
  rw [piece,h.join]
  exact congrArg (_ ⊔ ·) (p.middle_split m.step.le l)

end Mesh

theorem normal_form (h : s.Padding p w r) (hw : 0 < w) (hp : 16*w ≤ s.period)
    (hr : 4 ≤ r) (hu : LocalEven s.whole u) (q : s.Range u w) (t : s.Tests w u) :
    ∃ C : Circuit, C.length = 4 ∧ ValidCircuit (s.joined p) p.active 0 r C ∧ value C = u := by
  obtain ⟨m⟩ := mesh_exists hw (hp.trans h.period.le)
  have a := m.path h
  have b := m.between h q
  have e := m.cover
  cases em : m.pieces with
  | nil => exact (m.nonempty em).elim
  | cons c l =>
    rw [em] at a b e
    have sub : s.whole ≤ (sites (c::l)).sup (s.joined p) := by rw [e]; exact h.whole_le
    have v := m.all_valid h q t
    have valid : ∀ d ∈ m.cuts s, d.Valid u s.whole (s.joined p) (sites (c::l)) 0 r := by
      rw [e]
      exact v
    obtain ⟨C,sz,hc,eq⟩ := four_ring h.separate hu hr a sub (m.spaced s) valid b
    rw [e] at hc
    exact ⟨C,sz,hc,eq⟩

end Onsiteability.CircleNet
