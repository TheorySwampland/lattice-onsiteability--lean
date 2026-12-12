import Onsiteability.Anchored
import Onsiteability.Tile

/-!
# Detecting a doubly anchored term on a large torus

Periodize four configurations cut off just before or just after the two
coordinate lines through zero. In the mixed difference of the four sums,
every translated contribution vanishes except the origin. The surviving
summand is exactly the original anchored function. This avoids division
by the number of translations, which could lose torsion information.
-/

noncomputable section
namespace Onsiteability.Density
open Finset

variable {L A : Type} [AddCommGroup A] {n : ℕ}

/-- Copy centered representatives periodically in both directions. -/
def repeatField (n : ℕ) (x : Config L) : Config L := fun z ↦ x (wrap n z)

theorem repeat_periodic (n : ℕ) (x : Config L) : Periodic n (repeatField n x) := by
  have aux (z : Point) : translate (n • z) (repeatField n x) = repeatField n x := by
    have he : n • z = shift n z := by ext <;> simp [shift]
    funext i
    rw [translate, he, add_comm, repeatField, wrap_add_period]
    rfl
  exact ⟨aux ex,aux ey⟩

/-- One summand on the finite grid, with the indicated configuration
periodized before translating. -/
def term (f : Rule L A) (i : Grid n) (x : Config L) : A :=
  evaluate (translate (gridPoint i) (repeatField n x)) f

theorem sum_term (n : ℕ) (x : Config L) (f : Rule L A) :
    ∑ i : Grid n, term f i x = total n (repeatField n x) f := by
  have h := blocked_grid 1 n (repeatField n x) f
  have hs (z : Point) : shift 1 z = z := by simp [shift]
  simpa only [blocked,pow_one,hs,term,total] using h.symm

theorem wrapCoord_nonzero {i : ℤ} (hi : 0 < i) (hl : i < n) : wrapCoord n i ≠ 0 := by
  intro he
  have h0 : (0 : ℤ) ∈ segment n := mem_segment.mpr (by omega)
  have hz := wrapCoord_nonnegative_inj hi.le hl le_rfl (show (0 : ℤ) < n by omega)
    (he.trans (wrapCoord_of_mem h0).symm)
  exact hi.ne' hz

/-- Contributions away from coordinate zero cannot detect whether the
reference letter was inserted just before or just after this line. -/
theorem Axis.Anchored.off_line {D : Axis} {o : L} {f : Rule L A}
    (h : D.Anchored o f) {k : ℕ} (hf : D.Slab k f)
    (hw : ∀ z, D.height (wrap n z) = wrapCoord n (D.height z))
    (hn : 2*k < n) (i : Grid n)
    (hi : 0 < D.height (gridPoint i)) (hu : D.height (gridPoint i) < n) (x : Config L) :
    term f i (D.past o 1 x) = term f i (D.past o 0 x) := by
  unfold term
  by_cases hs : D.height (gridPoint i) ≤ k
  · have hm : D.height (gridPoint i) ∈ segment n := mem_segment.mpr (by omega)
    have he (a : ℤ) (ha : a ≤ 1) :
        evaluate (translate (gridPoint i) (repeatField n (D.past o a x))) f = 0 := by
      apply h.blank
      intro z hz
      rw [translate,repeatField,Axis.past,hw,map_add,hz,add_zero,wrapCoord_of_mem hm,
        ite_eq_right (by omega)]
    rw [he 1 le_rfl, he 0 (by decide)]
  · apply h.congr hf
    intro z hz hz'
    have hne : wrapCoord n (D.height (gridPoint i) + D.height z) ≠ 0 :=
      wrapCoord_nonzero (by omega) (by omega)
    simp only [translate,repeatField,Axis.past,hw,map_add]
    split <;> split <;> first | rfl | omega

theorem term_origin (f : Rule L A) {k : ℕ}
    (hf : ∀ x y : Config L, (∀ i ∈ box k, x i = y i) → evaluate x f = evaluate y f)
    (hn : 2*k < n) (x : Config L) :
    term f ((⟨0,by omega⟩, ⟨0,by omega⟩) : Grid n) x = evaluate x f := by
  unfold term
  apply hf
  intro i hi
  simp only [translate,repeatField,gridPoint,Nat.cast_zero,
    show ((0,0) : Point) = 0 from rfl, zero_add, wrap_of_mem (box_subset hn hi)]

variable (o : L)

/-- Uniformity of the sum on every sufficiently large square. -/
def Flat (f : Rule L A) : Prop :=
  ∃ N, ∀ n : ℕ, N ≤ n → ∀ x y : Config L,
    Periodic n x → Periodic n y → total n x f = total n y f

theorem flat_anchored_zero {f : Rule L A} (ha : east.Anchored o f) (hb : north.Anchored o f)
    (hs : Flat f) : f = 0 := by
  obtain ⟨N,hN⟩ := hs
  obtain ⟨k,hk⟩ := bounded_support f
  obtain ⟨a,hx⟩ := east.slab f
  obtain ⟨b,hy⟩ := north.slab f
  let n := N + 2*(a+b+k) + 1
  have hn : 0 < n := by unfold n; omega
  have h₁ : 2*a < n := by unfold n; omega
  have h₂ : 2*b < n := by unfold n; omega
  have h₃ : 2*k < n := by unfold n; omega
  let zero : Grid n := (⟨0,hn⟩,⟨0,hn⟩)
  have he (x y : Config L) : ∑ i : Grid n, term f i x = ∑ i : Grid n, term f i y := by
    rw [sum_term, sum_term]
    exact hN n (by unfold n; omega) _ _ (repeat_periodic _ _) (repeat_periodic _ _)
  apply rule_ext
  intro x
  let z := fun i : Grid n ↦
    term f i (north.past o 1 (east.past o 1 x)) - term f i (north.past o 0 (east.past o 1 x)) -
    (term f i (north.past o 1 (east.past o 0 x)) - term f i (north.past o 0 (east.past o 0 x)))
  have hz : ∑ i, z i = 0 := by
    unfold z
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
      he _ (north.past o 0 (east.past o 1 x)), sub_self, he _ (north.past o 0 (east.past o 0 x)),
      sub_self, sub_self]
  have hz' : ∑ i, z i = z zero := by
    apply sum_eq_single zero
    · intro i _ hi
      by_cases h : i.2.val = 0
      · have h' : 0 < i.1.val := Nat.pos_of_ne_zero fun h0 ↦
          hi (Prod.ext (Fin.ext h0) (Fin.ext h))
        have ht := ha.off_line hx (fun _ ↦ rfl) h₁ i (by change (0:ℤ) < i.1.val; omega)
          (by change (i.1.val : ℤ) < n; omega)
        unfold z
        simp only [east.past_comm north, ht, sub_self]
      · have ht := hb.off_line hy (fun _ ↦ rfl) h₂ i (by change (0:ℤ) < i.2.val; omega)
          (by change (i.2.val : ℤ) < n; omega)
        unfold z
        rw [ht, ht, sub_self, sub_self, sub_self]
    · simp
  have horigin : z zero = evaluate x f := by
    have h := congrArg (evaluate x) (show east.slice o 0 (north.slice o 0 f) = f by
      rw [show north.slice o 0 f = f from hb,show east.slice o 0 f = f from ha])
    simp only [Axis.evaluate_slice, zero_add] at h
    unfold z zero
    simp only [term_origin f hk h₃]
    exact h
  rw [hz',horigin] at hz
  rw [hz,map_zero]

end Onsiteability.Density
