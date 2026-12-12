import Onsiteability.CapSpread

/-! # The ranges of the two conjugations and the transformed cochains -/

noncomputable section
namespace Onsiteability

theorem bufferNat_le (r : ℕ) : r ≤ bufferNat r := by unfold bufferNat; nlinarith

theorem bufferNat_step (r : ℕ) : 8*(11*(r*r)) ≤ bufferNat r := by
  unfold bufferNat
  nlinarith

theorem Disk.Large.cap_room {D : Disk} {r : ℕ} (h : D.Large r) :
    2*(↑(2*bufferNat r:ℕ):ℝ) ≤ D.radius := by
  simp only [Nat.cast_mul,Nat.cast_ofNat,bufferNat_cast]
  unfold Large at h
  linarith [buffer_pos r]

namespace Cut

theorem to_cap {D : Disk} {r k : ℕ} (d : Cut) (c : Cell) (hd : D.Large r) {u v t : ℝ}
    (h : r ≤ k) (a : t-k ≤ u) (b : v ≤ t+k) :
    (d.circle c hd).slice u v ⊆ d.capSites D k t := by
  apply Finset.Subset.trans ((d.circle c hd).slice_mono a b)
  rw [show t+(k:ℝ) = t-k+2*k by ring,d.circle_strip]
  exact d.strip_widen D h (t-k) (2*k)

end Cut

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {c : Cell}

omit [Group B] in
theorem Factors.interval_range (hf : i.Factors a D r I c) (g k : B) :
    Bidirectional (a.cut.net D r c) a.cut.inside (2*(r*r)) (i.interval a D r I g k) := by
  obtain ⟨_,hp,hq,v⟩ := hf.2.2 g k
  have m := a.cut.geometric c D r
  have p := diskQCA_of_circuit (A := a.cut.inside) m
    (hp.enlarge (Finset.coe_subset.mpr Finset.inter_subset_left))
  have q := diskQCA_of_circuit (A := a.cut.inside) m
    (hq.enlarge (Finset.coe_subset.mpr Finset.inter_subset_left))
  rw [v,two_mul]
  exact p.both.mul q.both m

theorem pair_range (ha : a.Agrees D r F s) (g k : B) :
    Bidirectional (a.cut.net D r F.cell) a.cut.inside (2*(r*r)) (a.disk g * a.disk k) := by
  rw [two_mul]
  exact (ha.2 g).1.both.mul (ha.2 k).1.both (a.cut.geometric F.cell D r)

theorem interval_disk_range (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell) (g k : B) :
    Bidirectional (a.cut.net D r F.cell) a.cut.inside (3*(r*r))
      (i.interval a D r I g k * a.disk (g*k)) := by
  rw [show 3*(r*r) = 2*(r*r) + r*r by omega]
  exact (hf.interval_range _ _).mul (ha.2 (g*k)).1.both (a.cut.geometric F.cell D r)

end IntervalChoice
end Onsiteability
