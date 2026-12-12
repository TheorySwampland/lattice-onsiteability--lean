import Onsiteability.OpenMesh

/-! # The measured cuts and the bounded path in the open part of the circle -/

noncomputable section
namespace Onsiteability.CircleNet.OpenMesh
open Cut

variable {s : CircleNet} {t : Site → Region} {L r : ℕ} {w : ℝ} {i j : ℕ} {u : U}
  (m : Straight s t L r w)

def extra := s.replaceNet (m := t) (fun i j e ↦ (m.sep i j e).mono le_sup_right le_sup_right)

def cuts := (List.range (count s w+1)).map fun i ↦ s.layout (extra m) w (point w (i+1))

include m

theorem path : Path (s.n ⊔ t) L r (chain s w) := by
  have v := m.pos
  refine ⟨?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem (fun {i j} _ hj hij ↦ ?_)
    have q := bound m (List.mem_range.mp hj)
    exact s.slice_disjoint (mono v hij) (by linarith [lower v i])
  · rw [chain,List.isChain_map,List.isChain_range]
    intro i hi
    change Small L r (piece s w i ∪ piece s w (i+1))
    rw [piece,piece,s.slice_split (mono v (Nat.le_succ _)) (mono v (Nat.le_succ _))]
    apply m.small
    · linarith [lower v i]
    · linarith [bound m (by omega : i+1+1 ≤ count s w+1)]
    rw [step w (i+1),step w i]
    linarith
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have q := bound m (List.mem_range.mp hi)
    have b := m.mode (point w i) (point w (i+1)) (by linarith [lower v i]) (by linarith)
      (by rw [step]; linarith)
    rw [piece,Finset.sup_sup]
    exact b.mono (show (s.slice (point w i) (point w (i+1))).sup t ≤ _ from le_sup_right).1
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have q := bound m (List.mem_range.mp hi)
  exact m.small _ _ (by linarith [lower v i]) (by linarith) (by rw [step]; linarith)

theorem spaced : Spaced (cuts m) := by
  have v := m.pos
  apply List.pairwise_map.mpr
  refine List.pairwise_lt_range.imp_of_mem (fun {i j} _ hj hij ↦ ?_)
  have q := bound m (List.mem_range.mp hj)
  have b := gap v (Nat.succ_lt_succ hij)
  change Disjoint (s.slice (point w (i+1)-w) (point w (i+1)+w))
    (s.slice (point w (j+1)-w) (point w (j+1)+w))
  exact s.slice_disjoint (by linarith) (by linarith [lower v (i+1)])

theorem full (x : ℝ) :
    (s.layout (extra m) w x).full = (s.slice (x-w) (x+w)).sup (s.n ⊔ t) := by
  change s.band w x ⊔ (extra m).halfL w x ⊔ (extra m).halfR w x = _
  rw [sup_assoc,← (extra m).halves m.pos.le,Finset.sup_sup]
  rfl

theorem first (a : i ≤ count s w) :
    s.layout (extra m) w (point w (i+1)) ∈ cuts m :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

theorem valid (h : s.Reads u w 1) :
    ∀ d ∈ cuts m, d.Valid u s.whole (s.n ⊔ t) (arena s w) L r := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  let x := point w (i+1)
  have v := m.pos
  have l : 2*w ≤ x := lower v (i+1)
  have p : x ≤ s.period-2*w := bound m (List.mem_range.mp hi)
  have a : x-5*w+2*w ≤ x := by linarith
  have b : x+2*w ≤ x+5*w := by linarith
  have c : x+5*w+6*w ≤ x-5*w+s.period := by linarith [m.room]
  have z : 2*w ≤ s.period := by linarith [m.room]
  have q := m.mode (x-w) x (by linarith) (by linarith) (by linarith)
  have y := m.mode x (x+w) (by linarith) (by linarith) le_rfl
  refine ⟨h.2.1.window_left v.le a b c,h.2.1.window_right v.le a b c,s.halves v.le x,
    half_disjoint z x,(h.2.1.test h.1.1 v.le a b c).mpr (h.2.2 x),
    m.fresh.mono_right (sup_le ((extra m).sub _ _) ((extra m).sub _ _)),
    half_disjoint (s := extra m) z x,q,y,(full m x).le,?_,?_,?_⟩
  · change (s.slice (x-w) (x+w)).Nonempty
    have k := m.mode (x-w) (x+w) (by linarith) (by linarith) (by linarith)
    by_contra! e
    rw [e,Finset.sup_empty] at k
    exact Finset.not_nonempty_empty k
  · exact Finset.coe_subset.mpr (s.slice_mono (by change w ≤ x-w; linarith)
      (by change x+w ≤ s.period-w; linarith))
  exact m.small (x-w) (x+w) (by linarith) (by linarith) (by linarith)

end Onsiteability.CircleNet.OpenMesh
