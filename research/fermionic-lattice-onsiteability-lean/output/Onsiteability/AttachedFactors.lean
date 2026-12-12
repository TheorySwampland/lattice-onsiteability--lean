import Onsiteability.Attach

/-!
# Reuse the actual boundary circuit and the actual split

Only the two additional short schedules are appended. They are constructed
from routes, not from a requested discrepancy.
-/

noncomputable section
namespace Onsiteability.OddEndpoint
open RegularNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s : Section e) (V : G →* U) (χ : B → B → Bit)
  {F : Family G} {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B}
  {i : IntervalChoice B} {A : Finset Site} (p : Collar a.cut D r F.cell)
  (P : SlotPath a.cut D r I A i.split)

theorem attached_factors (hb : a.BoundaryValid D r F s) (hi : i.Factors a D r I F.cell)
    (hs : A ⊆ a.cut.belt D r) (hp : p.add = partialNet B A) (hr : Room i r)
    (b : B → B → B → Phase) :
    ∃ l q : B → B → Circuit,
      (attach s V χ i (mode 1 P.i) (mode 1 P.k) l q b).Factors (a.enlarged s p V) D r I F.cell ∧
      (∀ g h, value (l g h) = cord χ (mode 1 P.i) (mode 1 P.j) g h) ∧
      (∀ g h, value (q g h) = cord χ (mode 1 P.j) (mode 1 P.k) g h) := by
  have hr' : 2 ≤ r := (Nat.le_add_left _ _).trans (hr 1 1).1
  choose l hl dl el using fun g h ↦ SlotPath.along hp P.first hr' (χ g h)
  choose q hq dq eq using fun g h ↦ SlotPath.along hp P.last hr' (χ g h)
  refine ⟨l,q,⟨hi.1,hi.2.1,fun g h ↦ ?_⟩,el,eq⟩
  obtain ⟨had,h₁,h₂,hc⟩ := (IntervalChoice.enlarged_factors s p V hi).2.2 g h
  have hx := SlotPath.end_le hp hs P.start.1 P.start.2
  have hy := SlotPath.end_le hp hs P.finish.1 P.finish.2
  refine ⟨had.insert_modes (x := mode 1 P.i) (y := mode 1 P.k)
    (hx.1 (by simp [slot])) (hy.1 (by simp [slot])) (χ g h),
    h₁.append_short (hl g h) (hr g h).1 (dl g h),
    h₂.append_short (hq g h) (hr g h).2 (dq g h),?_⟩
  have hm (j : Site) (hj : j ∈ A) : mode 1 j ∈ (a.cut.inside.sup p.add).1 :=
    (SlotPath.all_le hp hs hj).1 (by simp [slot])
  have hf : LocalEven (a.cut.inside.sup p.add) (cord χ (mode 1 P.i) (mode 1 P.j) g h) :=
    power_local (pair_local (hm _ P.start.1) (hm _ P.last.start.1)) _
  have ht : LocalEven (a.cut.inside.sup (a.cut.net D r F.cell)) (value (i.last g h)) :=
    (hi.2.2 g h).2.2.1.local_value.mono (Finset.sup_mono Finset.inter_subset_left)
  rw [attached_interval s V χ l q b p hb hi (hm _ P.start.1) (hm _ P.finish.1),
    attached_left s V χ l q b (m := mode 1 P.j) el,(hi.2.2 g h).2.2.2,
    split χ (mode 1 P.i) (mode 1 P.j) (mode 1 P.k),
    interchange (ht.commute hf (Prod.disjoint_iff.mp p.disjoint))]
  change _ = _ * value (i.last g h ++ q g h)
  rw [value_append,eq]
  rfl

end Onsiteability.OddEndpoint
