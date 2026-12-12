import Onsiteability.IntervalMargin

/-!
# From angular samples to simple routes of fresh modes

An interval of any length is sampled in steps of at most one.
The auxiliary modes are those on the old inner band, including at
the ends. Repeated sites are harmless in the sampled walk.
-/

noncomputable section
namespace Onsiteability

theorem Route.of_interval {L r : ℕ} {S : Set Site} {a b : ℝ} {i j : Site}
    (f : ℝ → Site → Prop) (ab : a ≤ b) (hi : f a i) (hj : f b j)
    (full : ∀ x, ∃ m, f x m) (mem : ∀ x ∈ Set.Icc a b, ∀ m, f x m → m ∈ S)
    (step : ∀ x y m n, x ≤ y → y ≤ x+1 → f x m → f y n → Small L r {m,n}) :
    Route L r S i j := by
  apply of_walk (mem b ⟨ab,le_rfl⟩ j hj)
  obtain ⟨d,hd⟩ := exists_nat_ge (b-a)
  suffices ∀ x, a ≤ x → x ≤ b → b-x ≤ (d:ℝ) → ∀ m, f x m →
      Relation.ReflTransGen (fun p q ↦ p ∈ S ∧ Small L r {p,q}) m j from
    this a le_rfl ab hd i hi
  clear hd
  induction d with
  | zero =>
    intro x ax xb e m hm
    simp only [Nat.cast_zero] at e
    exact .single ⟨mem x ⟨ax,xb⟩ m hm,step _ _ _ _ xb (by linarith) hm hj⟩
  | succ d ih =>
    intro x ax xb e m hm
    by_cases h : b ≤ x+1
    · exact .single ⟨mem x ⟨ax,xb⟩ m hm,step _ _ _ _ xb h hm hj⟩
    obtain ⟨n,hn⟩ := full (x+1)
    rw [Nat.cast_succ] at e
    exact .head ⟨mem x ⟨ax,xb⟩ m hm,step x (x+1) m n (by linarith) le_rfl hm hn⟩
      (ih (x+1) (by linarith) (by linarith) (by linarith) n hn)

namespace Disk

def Anchor (D : Disk) (r : ℕ) (x : ℝ) (i : Site) :=
  i ∈ innerBand D r ∧ ∃ k : ℤ,
    |D.radius * (position i - D.center).arg + k * D.circumference - x| ≤ 8

variable {D : Disk} {r R : ℕ} {x y : ℝ} {i j : Site}

theorem Large.anchors (h : D.Large r) (x : ℝ) : ∃ i, D.Anchor r x i := by
  obtain ⟨i,hi,he,hk⟩ := h.anchor x
  exact ⟨i,Finset.mem_sdiff.mpr ⟨hi,he⟩,hk⟩

theorem Anchor.slice (a : D.Anchor r x i) (h : D.Large r) (d : Cut) :
    i ∈ (d.interior Unit h).slice (x-9) (x+9) := by
  obtain ⟨m,k,hk⟩ := a
  obtain ⟨e,f⟩ := abs_le.mp hk
  refine (d.interior Unit h).mem.mpr ⟨Finset.mem_union_right _ m,k,?_⟩
  change x-9 ≤ D.radius * (position i - D.center).arg + k * D.circumference ∧
    D.radius * (position i - D.center).arg + k * D.circumference < x+9
  constructor <;> linarith

theorem Anchor.ne (a : D.Anchor r x i) (b : D.Anchor r y j) (h : D.Large r) (d : Cut)
    (p : x+18 ≤ y) (q : y+18 ≤ x+D.circumference) : i ≠ j := by
  intro e
  subst j
  have u := (d.interior Unit h).slice_disjoint (by linarith : x+9 ≤ y-9)
    (by change y+9 ≤ x-9+D.circumference; linarith :
      y+9 ≤ x-9 + (d.interior Unit h).period)
  exact Finset.disjoint_left.mp u (a.slice h d) (b.slice h d)

theorem Anchor.step (a : D.Anchor r x i) (b : D.Anchor r y j) (h : D.Large r) (d : Cut)
    (hR : beltBound r ≤ R) (p : x ≤ y) (q : y ≤ x+1) : Small 0 R {i,j} := by
  let s := d.interior Unit h
  have sub : ({i,j} : Finset Site) ⊆ s.slice (x-9) (y+9) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨s.slice_mono le_rfl (by linarith : x+9 ≤ y+9) (a.slice h d),
      s.slice_mono (by linarith : x-9 ≤ y-9) le_rfl (b.slice h d)⟩
  have sm := d.interior_small Unit h (x-9) (y+9) (by linarith [width_min r])
  intro u hu v hv
  obtain ⟨k,hk⟩ := sm u (sub hu) v (sub hv)
  exact ⟨k,hk.1.trans hR,hk.2.trans hR⟩

end Disk
end Onsiteability
