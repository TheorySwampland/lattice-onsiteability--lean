import Onsiteability.LocalizedSwap

/-! # Spectator invariance needs a pointwise inclusion only on active sites -/

noncomputable section
namespace Onsiteability.CircleNet
open scoped Classical

def replaceNet (s : CircleNet) {m : Site → Region} (g : Separated m) : CircleNet :=
  {s with n := m, separated := g}

variable {s : CircleNet} {m : Site → Region} {w : ℝ} {u : U} {L j k : ℕ}

theorem active_arc (g : Separated m) (le : ∀ i ∈ s.active, s.n i ≤ m i) (a b : ℝ) :
    (s.replaceNet g).arc a b ⊓ s.whole = s.arc a b := by
  let f := fun i ↦ if i ∈ s.active then s.n i else ⊥
  have sub (i) : f i ≤ m i := by
    unfold f
    split
    · next h => exact le _ h
    exact bot_le
  have eq {A : Finset Site} (h : A ⊆ s.active) : A.sup s.n = A.sup f :=
    Finset.sup_congr rfl fun i hi ↦ (ite_eq_left (h hi)).symm
  change (s.slice a b).sup m ⊓ s.active.sup s.n = (s.slice a b).sup s.n
  rw [inf_comm,eq (Finset.Subset.refl _),eq (s.slice_sub a b),g.inf_subnet sub,
    Finset.inter_eq_right.mpr (s.slice_sub a b)]

theorem Range.extend_active (h : s.Range u w) (l : LocalEven s.whole u)
    (g : Separated m) (le : ∀ i ∈ s.active, s.n i ≤ m i)
    (v : (s.replaceNet g).Range u w) (hw : 0 ≤ w) (p : 16*w ≤ s.period) (x : ℝ) :
    (s.replaceNet g).flow u w x = s.flow u w x :=
  h.same_flow v l hw p p (Finset.sup_mono_fun le) x (active_arc g le _ _) (active_arc g le _ _)

theorem Step.shrink (h : s.Step L j w) (e : k ≤ j) : s.Step L k w :=
  fun x a y b v ↦ h x a y b (v.widen e)

theorem Step.replaceNet (h : s.Step L j w) (g : Separated m) :
    (s.replaceNet g).Step L j w := h

theorem Step.extend_flow (h : s.Step L j w) (hw : 0 ≤ w) (p : 16*w ≤ s.period)
    (sub : s.active ⊆ torus L) (v : Mobile s.n (torus L) L j u)
    (l : LocalEven s.whole u) (g : Separated m) (le : ∀ i ∈ torus L, s.n i ≤ m i) :
    (s.replaceNet g).Range u w ∧ ∀ x, (s.replaceNet g).flow u w x = s.flow u w x := by
  have a (i) (hi : i ∈ s.active) := le i (sub hi)
  have b := h.mobile le_rfl sub l v
  have c := (h.replaceNet g).mobile le_rfl sub (l.mono (Finset.sup_mono_fun a)) (v.extend g le)
  exact ⟨c,b.extend_active l g a c hw p⟩

end Onsiteability.CircleNet
