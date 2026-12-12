import Onsiteability.PeriodTest
import Mathlib.Tactic.Ring

/-!
# A local rule is determined modulo divergence by its periodic sums

A constant ambiguity at each volume leaves precisely one constant density.
If every sum is zero, the two consecutive side lengths remove even a torsion
constant. This argument also works with Z/2 coefficients.
-/

noncomputable section
namespace Onsiteability.Density

variable {L A : Type} [AddCommGroup A]

theorem total_add (n : ℕ) (x : Config L) (f g : Rule L A) :
    total n x (f+g) = total n x f + total n x g := by simp only [total,map_add]

theorem total_sub (n : ℕ) (x : Config L) (f g : Rule L A) :
    total n x (f-g) = total n x f - total n x g := by simp only [total,map_sub]

theorem total_const (n : ℕ) (x : Config L) (a : A) : total n x (const L a) = n^2 • a := by
  rw [total, square, end_mul, sweep_fixed (move_const ey a), map_nsmul,
    sweep_fixed (move_const ex a), map_nsmul, map_nsmul, evaluate_const, pow_two, mul_smul]

theorem total_background (n : ℕ) (o : L) (f : Rule L A) :
    total n (fun _ ↦ o) f = n^2 • evaluate (fun _ ↦ o) f := by
  have hb : repeatField n (fun _ ↦ o) = fun _ ↦ o := rfl
  have ht : ∑ i : Grid n, term f i (fun _ ↦ o) = n^2 • evaluate (fun _ ↦ o) f := by
    change ∑ _ : Grid n, evaluate (fun _ ↦ o) f = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  rw [sum_term,hb] at ht
  exact ht

theorem total_div {n : ℕ} {x : Config L} (hx : Periodic n x) (u v : Rule L A) :
    total n x (dx u + dy v) = 0 := by
  have h := telescope 1 n (x := x) (by simpa using hx) u v
  simpa only [pow_one,div,total,dx,dy] using h

/-- A Bézout identity for consecutive squares. -/
theorem consecutive (n : ℕ) (x : A) :
    (2*(n : ℤ)+3) • (n^2 • x) - (2*(n : ℤ)-1) • ((n+1)^2 • x) = x := by
  have he : (2*(n : ℤ)+3)*(↑(n^2 : ℕ)) - (2*(n:ℤ)-1)*(↑((n+1)^2 : ℕ)) = 1 := by
    push_cast
    ring
  rw [← natCast_zsmul x (n^2), ← natCast_zsmul x ((n+1)^2),
    ← mul_smul, ← mul_smul, ← sub_smul, he, one_smul]

/-- Configuration-independent sums on all large tori characterize a spatial
divergence up to a unique constant. -/
theorem flat_iff (o : L) (f : Rule L A) :
    Flat f ↔ ∃ u v, f = const L (evaluate (fun _ ↦ o) f) + (dx u + dy v) := by
  constructor
  · rintro ⟨N,hN⟩
    obtain ⟨u,v,w,he,hx,hy⟩ := anchored_decomposition o f
    have hw : Flat w := by
      refine ⟨N,fun n hn x y hp hq ↦ ?_⟩
      have hs := hN n hn x y hp hq
      rw [he,total_add n x _ w,total_add n y _ w,total_add n x,total_add n y,total_div hp,total_div hq,
        total_const,total_const] at hs
      exact add_left_cancel hs
    refine ⟨u,v,?_⟩
    rwa [flat_anchored_zero o hx hy hw,add_zero] at he
  · rintro ⟨u,v,he⟩
    refine ⟨0,fun n _ x y hp hq ↦ ?_⟩
    rw [he,total_add n x,total_add n y,total_const,total_const,total_div hp,total_div hq]

/-- No extra constant survives if all sufficiently large sizes are used. -/
theorem sum_zero_iff (o : L) (f : Rule L A) :
    (∃ N, ∀ n : ℕ, N ≤ n → ∀ x : Config L, Periodic n x → total n x f = 0) ↔
    ∃ u v, f = dx u + dy v := by
  constructor
  · rintro ⟨N,hN⟩
    have hf : Flat f := ⟨N, fun n hn x y hx hy ↦ (hN n hn x hx).trans (hN n hn y hy).symm⟩
    obtain ⟨u,v,he⟩ := (flat_iff o f).mp hf
    have hz (n : ℕ) (hn : N ≤ n) : n^2 • evaluate (fun _ ↦ o) f = 0 := by
      rw [← total_background]
      exact hN n hn _ ⟨rfl,rfl⟩
    have h := consecutive N (evaluate (fun _ ↦ o) f)
    rw [hz N le_rfl, hz _ (Nat.le_succ N), smul_zero, smul_zero, sub_zero] at h
    rw [← h, map_zero, zero_add] at he
    exact ⟨u,v,he⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨0,fun _ _ _ hx ↦ total_div hx _ _⟩

end Onsiteability.Density
