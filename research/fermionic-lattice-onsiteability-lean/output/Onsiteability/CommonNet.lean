import Onsiteability.MissingFactor
import Onsiteability.BeltNet
import Onsiteability.Reference

/-! # The missing net and its physical onsite representation -/

noncomputable section
namespace Onsiteability.CommonDevice

variable {D : Disk} {d : Cut} {r R : ℕ} {x : Site}

theorem keep_geo (d : Cut) (D : Disk) (r : ℕ) (c : Cell) : Geometric (keep d D r c) := by
  intro x
  rw [keep]
  split
  · exact d.geometric c D r x
  · simp [Located]

theorem missing_geo (d : Cut) (D : Disk) (r n : ℕ) (c : Cell) :
    Geometric (missing d D r n c) := by
  intro x
  rw [missing]
  split
  · apply Located.sup
    · unfold fill
      apply Located.sup _ (Pack.located_add ..)
      apply Located.sup
      · split
        · simp [Located]
        · exact (c.device x).located x 0
      · split
        · exact trivial.located x 1
        · simp [Located]
    · simp [Located,label]
  · simp [Located]

theorem raw_geo (d : Cut) (D : Disk) (r n : ℕ) (c : Cell) :
    Geometric (raw d D r n c) := fun x ↦
  (keep_geo d D r c x).sup (missing_geo d D r n c x)

theorem disjoint (d : Cut) (D : Disk) (r n : ℕ) (c : Cell) (A : Finset Site) :
    Disjoint (A.sup (keep d D r c)) (A.sup (missing d D r n c)) := by
  refine Finset.disjoint_sup_left.mpr fun i _ ↦ Finset.disjoint_sup_right.mpr fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    exact apart_missing ..
  · exact ((raw_geo d D r n c).separated i j h).mono le_sup_left le_sup_right

theorem keep_total (hd : d.Valid D r) (c : Cell) :
    (D.outer r).sup (keep d D r c) = d.inside.sup (d.net D r c) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [keep]
    split
    · next hx => exact Finset.le_sup hx
    · exact bot_le
  · apply Finset.sup_le
    intro x hx
    exact Finset.le_sup_of_le (hd.2.1 hx) (by rw [keep,ite_eq_left hx])

theorem mode_eq (hd : d.Valid D r) (hr : r ≤ R) (n : ℕ) (c : Cell)
    (hx : x ∈ D.outer r) :
    (raw d D r n c x).1 = ((outerCut D r n).net D R c x).1 := by
  rw [outer_net hr]
  by_cases e : x ∈ D.collar r
  · rw [raw_belt e,ite_eq_left e]
    exact congrArg ((c.net x).1 ⊔ ·) (full_modes x (base_bound hd x) n)
  · rw [raw_core hd hx e,ite_eq_right e,sup_bot_eq]

theorem supplement {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
    (he : Central e) (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : Site) :
    ∃ v : G →* U, Onsite e (missing d D r (Nat.card B) c x) v ∧
      Reference e (missing d D r (Nat.card B) c x) v := by
  by_cases h : x ∈ D.collar r
  · rw [missing,ite_eq_left h]
    obtain ⟨m,eq,H⟩ := has_regular_padding he
    refine H _ _ ?_ (label_free d D r (Nat.card B) c x)
    change Nat.card B - 1 = m
    omega
  · rw [missing,ite_eq_right h]
    obtain ⟨⟨hm,hn,ha,hi,hs⟩,hp⟩ := empty_even_ray
    exact ⟨1,⟨fun _ ↦ LocalEven.one _,(parity_bosonic (by rfl)).symm⟩,
      1,hm,hn,ha,hi,hs,hp,one_mul _,fun _ ↦ one_mul _⟩

end Onsiteability.CommonDevice
