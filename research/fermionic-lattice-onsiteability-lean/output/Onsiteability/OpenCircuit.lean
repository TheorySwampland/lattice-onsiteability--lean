import Onsiteability.OpenLayout

/-! # Exact open-chain implementation within the noncollapsed part of a circle -/

noncomputable section
namespace Onsiteability.CircleNet
open Cut

variable {s : CircleNet} {t : Site → Region} {L r : ℕ} {w : ℝ} {i j : ℕ} {u : U}
  (m : Straight s t L r w)
include m

namespace OpenMesh

theorem away (hi : i < count s w) (hj : j ≤ count s w) :
    Disjoint (s.slice (point w (j+1)-w) (point w (j+1)+w))
      (s.slice (point w (i+1)+w) (point w (i+1+1)-w)) := by
  have v := m.pos
  have a := bound m (by omega : i+1+1 ≤ count s w+1)
  have b := bound m (by omega : j+1 ≤ count s w+1)
  rcases le_or_gt j i with h|h
  · exact s.slice_disjoint (by linarith [mono v (Nat.succ_le_succ h)]) (by linarith [lower v (j+1)])
  exact (s.slice_disjoint (by linarith [mono v (show i+1+1 ≤ j+1 by omega)] :
    point w (i+1+1)-w ≤ point w (j+1)-w) (by linarith [lower v (i+1)])).symm

theorem avoids (hi : i < count s w) :
    Avoids (cuts m) (s.arc (point w (i+1)+w) (point w (i+1+1)-w) ⊔
      (extra m).arc (point w (i+1)+w) (point w (i+1+1)-w)) := by
  intro d hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
  rw [full]
  have e := Prod.disjoint_iff.mpr (m.sep.on_sets (away m hi (Nat.le_of_lt_succ (List.mem_range.mp hj))))
  conv at e => rhs; rw [Finset.sup_sup]
  exact e

theorem between (h : s.Range u w) :
    ∀ c ∈ body s w (count s w), Between (s.n ⊔ t) s.whole u (cuts m) c := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  have a := List.mem_range.mp hi
  have v := m.pos
  have y : point w (i+1)+2*w ≤ point w (i+1+1) := by rw [step w (i+1)]; linarith
  have z : point w (i+1+1)+6*w ≤ point w (i+1)+s.period := by
    rw [step w (i+1)]
    linarith [m.room]
  refine ⟨_,first m a.le,_,first m (i := i+1) a,_,_,_,h.segment v.le y z,
    s.middle_split v.le y,?_,m.fresh.mono_right ((extra m).sub _ _),avoids m a⟩
  rw [piece,Finset.sup_sup]
  exact congrArg (_ ⊔ ·) ((extra m).middle_split v.le y)

end OpenMesh

open OpenMesh

theorem Straight.four (h : s.Reads u w 1) :
    ∃ C : Circuit, C.length = 4 ∧ ValidCircuit (s.n ⊔ t) (arena s w) L r C ∧
      AgreesOn (value C) u ((s.slice (6*w) (s.period-6*w)).sup (s.n ⊔ t)) := by
  have b := path m
  have a := subset m
  rw [chain_eq] at b a
  obtain ⟨C,l,v,e⟩ := four_open m.sep h.1 m.bound b a (spaced m) (valid m h) (between m h.2.1)
  exact ⟨C,l,v,fun _ hx ↦ e _ (localAlg_mono (Finset.sup_mono (middle m)) hx)⟩

end Onsiteability.CircleNet
