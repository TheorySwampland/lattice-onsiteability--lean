import Onsiteability.EdgeWindow

/-!
# A chain of consecutive blocks away from a single collapsed coordinate

Only non-wrapping arcs require modes and small physical diameter.
The first block is the parity buffer of the open construction.
-/

noncomputable section
namespace Onsiteability.CircleNet
open Cut

structure Straight (s : CircleNet) (t : Site → Region) (L r : ℕ) (w : ℝ) : Prop where
  pos : 0 < w
  room : 24*w ≤ s.period
  bound : 4 ≤ r
  sep : Separated (s.n ⊔ t)
  fresh : Disjoint s.whole (s.active.sup t)
  small : ∀ a b : ℝ, 0 < a → b ≤ s.period → b ≤ a+8*w → Small L r (s.slice a b)
  mode : ∀ a b : ℝ, 0 < a → b ≤ s.period → a+w ≤ b → ((s.slice a b).sup t).1.Nonempty

namespace OpenMesh

def count (s : CircleNet) (w : ℝ) := ⌊(s.period-8*w)/(4*w)⌋₊
def point (w : ℝ) (i : ℕ) := 2*w+i*(4*w)
def piece (s : CircleNet) (w : ℝ) (i : ℕ) := s.slice (point w i) (point w (i+1))
def chain (s : CircleNet) (w : ℝ) := (List.range (count s w+1)).map (piece s w)
def body (s : CircleNet) (w : ℝ) (k : ℕ) := (List.range k).map fun i ↦ piece s w (i+1)
def arena (s : CircleNet) (w : ℝ) := s.slice w (s.period-w)

variable {s : CircleNet} {t : Site → Region} {L r : ℕ} {w : ℝ} {i k : ℕ}
  (m : Straight s t L r w)

theorem chain_eq (s : CircleNet) (w : ℝ) :
    chain s w = piece s w 0 :: body s w (count s w) := by
  rw [chain,List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

theorem step (w : ℝ) (i : ℕ) : point w (i+1) = point w i + 4*w := by
  simp only [point,Nat.cast_add,Nat.cast_one]
  ring

theorem mono (p : 0 < w) (h : i ≤ k) : point w i ≤ point w k :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))

theorem lower (p : 0 < w) (i : ℕ) : 2*w ≤ point w i :=
  le_add_of_nonneg_right (by positivity)

theorem gap (p : 0 < w) (h : i < k) : point w i + 4*w ≤ point w k := by
  rw [← step]
  exact mono p h

theorem run_sites (s : CircleNet) (p : 0 < w) (k : ℕ) :
    sites (body s w k) = s.slice (point w 1) (point w (k+1)) := by
  induction k with
  | zero =>
    rw [body,List.range_zero,List.map_nil,sites]
    exact (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨_,_,a,b⟩ := s.mem.mp hx
      exact b.not_ge a).symm
  | succ k ih =>
    have e : body s w (k+1) = body s w k ++ [piece s w (k+1)] := by
      rw [body,body,List.range_succ,List.map_append,List.map_singleton]
    rw [e,sites_append,ih,sites,sites,Finset.union_empty,piece,
      s.slice_split (mono p (by omega)) (mono p (by omega))]

include m

theorem last :
    s.period-6*w ≤ point w (count s w+1) ∧ point w (count s w+1) ≤ s.period-2*w := by
  have y := m.pos
  have p : 0 < 4*w := by positivity
  have a : (count s w:ℝ)*(4*w) ≤ s.period-8*w :=
    (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg (by linarith [m.room]) p.le))
  have b : s.period-8*w < ((count s w:ℝ)+1)*(4*w) :=
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  rw [step,point]
  constructor <;> linarith

theorem bound (h : i ≤ count s w+1) : point w i ≤ s.period-2*w :=
  (mono m.pos h).trans (last m).2

theorem middle : s.slice (6*w) (s.period-6*w) ⊆ sites (body s w (count s w)) := by
  rw [run_sites s m.pos]
  exact s.slice_mono (by simp [point]; linarith) (last m).1

theorem subset : sites (chain s w) ⊆ arena s w := by
  rw [chain_eq,sites,run_sites s m.pos,piece]
  have q := m.pos
  apply Finset.union_subset
  · exact s.slice_mono (by linarith [lower q 0]) (by linarith [bound m (by omega : 1 ≤ count s w+1)])
  exact s.slice_mono (by linarith [lower q 1]) (by linarith [(last m).2])

end OpenMesh
end Onsiteability.CircleNet
