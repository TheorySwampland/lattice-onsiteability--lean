import Onsiteability.Periodic

/-!
# Centered lattice patches

Elementary integer estimates for the declared periodic convention. In particular
the cell origins of all translated gates meeting a fixed patch are themselves
in a fixed patch once the torus is large enough.
-/

namespace Onsiteability

/-- Finite square of radius `k` centered at zero in the plane. -/
def box (k : ℕ) : Finset Site := torus (2*k+1)

theorem mem_segment {n : ℕ} {x : ℤ} :
    x ∈ segment n ↔ -((n : ℤ) / 2) ≤ x ∧ x < (n : ℤ) - (n : ℤ) / 2 :=
  Finset.mem_Ico

theorem mem_box {k : ℕ} {x : Site} :
    x ∈ box k ↔ x.1.natAbs ≤ k ∧ x.2.natAbs ≤ k := by
  simp only [box, torus, Finset.mem_product, mem_segment]
  omega

theorem box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n := by
  intro x hx
  rw [mem_box] at hx ⊢
  exact ⟨hx.1.trans h, hx.2.trans h⟩

theorem box_subset {k L : ℕ} (h : 2*k < L) : box k ⊆ torus L := by
  intro x hx
  rw [mem_box] at hx
  rw [torus, Finset.mem_product, mem_segment, mem_segment]
  omega

theorem within_box (S : Finset Site) : ∃ k, S ⊆ box k := by
  let f := fun x : Site ↦ max x.1.natAbs x.2.natAbs
  refine ⟨S.sup f, fun x hx ↦ mem_box.mpr ?_⟩
  exact max_le_iff.mp (Finset.le_sup (f := f) hx)

@[simp] theorem wrapCoord_add_period (L : ℕ) (x z : ℤ) :
    wrapCoord L (x + (L : ℤ)*z) = wrapCoord L x := by
  rw [wrapCoord, add_right_comm, Int.add_mul_emod_self_left]
  rfl

@[simp] theorem wrap_add_period (L : ℕ) (x z : Site) :
    wrap L (x + shift L z) = wrap L x :=
  Prod.ext (wrapCoord_add_period _ _ _) (wrapCoord_add_period _ _ _)

theorem near_box {L a r : ℕ} {x y : Site} (hx : x ∈ box a) (hy : y ∈ torus L)
    (h : Near L r x y) (hL : 2*(a+r) < L) : y ∈ box (a+r) := by
  obtain ⟨z, h1, h2⟩ := h
  rw [mem_box] at hx
  have hz : y + shift L z ∈ box (a+r) := mem_box.mpr (by omega)
  have hw := wrap_of_mem (box_subset hL hz)
  rw [wrap_add_period, wrap_of_mem hy] at hw
  exact hw.symm ▸ hz

theorem close_of_near_box {L a r : ℕ} {x y : Site} (hx : x ∈ box a) (hy : y ∈ torus L)
    (h : Near L r x y) (hL : 2*(a+r) < L) : close r x y := by
  obtain ⟨z, hz⟩ := h
  rw [mem_box] at hx
  have hy' : y + shift L z ∈ box (a+r) := mem_box.mpr (by unfold close at hz; omega)
  have hw := wrap_of_mem (box_subset hL hy')
  rw [wrap_add_period, wrap_of_mem hy] at hw
  exact hw.symm ▸ hz

theorem wrapCoord_eq_add (L : ℕ) (x : ℤ) :
    ∃ k : ℤ, x = wrapCoord L x + (L : ℤ)*k := by
  refine ⟨(x + (L : ℤ)/2) / L, ?_⟩
  have h := Int.emod_add_mul_ediv (x + (L : ℤ)/2) L
  unfold wrapCoord
  omega

theorem translate_bound {q n k r : ℕ} (hq : 0 < q) (hn : 2 * (k+r) < n)
    {x z : ℤ} (hx : x.natAbs ≤ r) (hz : z ∈ segment n)
    (hy : (wrapCoord (q*n) (x + (q : ℤ)*z)).natAbs ≤ k) : z.natAbs ≤ k+r := by
  let y := wrapCoord (q*n) (x + (q : ℤ)*z)
  obtain ⟨t, ht⟩ := wrapCoord_eq_add (q*n) (x + (q : ℤ)*z)
  let w := z - (n : ℤ)*t
  have he : (q : ℤ) * w = y - x := by
    rw [Nat.cast_mul] at ht
    change x + (q : ℤ)*z = y + _ at ht
    unfold w
    rw [mul_sub, ← mul_assoc]
    omega
  have hw : w.natAbs ≤ k+r := by
    have hq' : w.natAbs ≤ ((q : ℤ) * w).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ hq
    rw [he] at hq'
    change y.natAbs ≤ k at hy
    omega
  have hw' : w ∈ segment n := mem_segment.mpr (by omega)
  have hc : z = w + (n : ℤ)*t := by unfold w; omega
  have hh := congrArg (wrapCoord n) hc
  rw [wrapCoord_of_mem hz, wrapCoord_add_period, wrapCoord_of_mem hw'] at hh
  exact hh.symm ▸ hw

theorem anchor_bound {q n k r : ℕ} (hq : 0 < q) (hn : 2*(k+r) < n)
    {x z : Site} (hx : x ∈ box r) (hz : z ∈ torus n)
    (hy : wrap (q*n) (x + shift q z) ∈ box k) : z ∈ box (k+r) := by
  rw [mem_box] at hx hy ⊢
  rw [torus, Finset.mem_product] at hz
  exact ⟨translate_bound hq hn hx.1 hz.1 hy.1, translate_bound hq hn hx.2 hz.2 hy.2⟩

theorem translated_mem_box {q m r : ℕ} {x z : Site} (hx : x ∈ box r) (hz : z ∈ box m) :
    x + shift q z ∈ box (r + q*m) := by
  rw [mem_box] at hx hz ⊢
  exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add hx.1 (by
    rw [shift, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q hz.1)),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx.2 (by
    rw [shift, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q hz.2))⟩

end Onsiteability
