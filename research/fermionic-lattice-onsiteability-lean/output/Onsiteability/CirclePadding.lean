import Onsiteability.CirclePropagation

/-!
# Extending the belt by fresh registers in the same real coordinate

s describes the physical band. p carries only the added factors and can
have more active sites. Blocks are placed on the sites of p. The joined
net uses the original factors exactly on their old active set.
-/

noncomputable section
namespace Onsiteability.CircleNet
open scoped Classical
open Cut

variable (s p : CircleNet)

def joined (x : Site) := (if x ∈ s.active then s.n x else ⊥) ⊔ p.n x

structure Padding (w : ℝ) (r : ℕ) : Prop where
  sub : s.active ⊆ p.active
  coord : s.coord = p.coord
  period : s.period = p.period
  fresh : Disjoint s.whole p.whole
  separate : Separated (s.joined p)
  mode : ∀ a, (p.arc a (a+w)).1.Nonempty
  small : ∀ a b, b ≤ a + 16*w → Small 0 r (p.slice a b)

theorem geometric_joined (a : Geometric s.n) (b : Geometric p.n) : Geometric (s.joined p) := by
  intro x
  unfold joined
  apply Located.sup _ (b x)
  split
  · exact a x
  · exact located_bot _

variable {s p} {w : ℝ} {r : ℕ}

theorem Padding.same (h : s.Padding p w r) (x : Site) (k : ℤ) :
    s.lift x k = p.lift x k := by rw [lift,lift,h.coord,h.period]

theorem Padding.active_iff (h : s.Padding p w r) {x : Site} {a b : ℝ} :
    x ∈ s.slice a b ↔ x ∈ s.active ∧ x ∈ p.slice a b := by
  rw [mem,mem]
  simp_rw [h.same]
  exact ⟨fun x ↦ ⟨x.1,h.sub x.1,x.2⟩,fun x ↦ ⟨x.1,x.2.2⟩⟩

theorem Padding.join (h : s.Padding p w r) (a b : ℝ) :
    (p.slice a b).sup (s.joined p) = s.arc a b ⊔ p.arc a b := by
  refine le_antisymm (Finset.sup_le fun x hx ↦ sup_le ?_ ?_) (sup_le ?_ ?_)
  · split
    · next e =>
      exact (show s.n x ≤ s.arc a b from Finset.le_sup (h.active_iff.mpr ⟨e,hx⟩)).trans le_sup_left
    · exact bot_le
  · exact (show p.n x ≤ p.arc a b from Finset.le_sup hx).trans le_sup_right
  · refine Finset.sup_le (fun x hx ↦ ?_)
    have e := h.active_iff.mp hx
    refine le_trans ?_ (Finset.le_sup (f := s.joined p) e.2)
    rw [joined,ite_eq_left e.1]
    exact le_sup_left
  · exact Finset.sup_le fun _ hx ↦ le_sup_right.trans (Finset.le_sup (f := s.joined p) hx)

theorem Padding.whole_le (h : s.Padding p w r) : s.whole ≤ p.active.sup (s.joined p) := by
  refine Finset.sup_le fun x hx ↦ le_trans ?_ (Finset.le_sup (f := s.joined p) (h.sub hx))
  rw [joined,ite_eq_left hx]
  exact le_sup_left

theorem Padding.has_mode (h : s.Padding p w r) {a b : ℝ} (ab : a+w ≤ b) :
    ((p.slice a b).sup (s.joined p)).1.Nonempty := by
  rw [h.join]
  have t : p.arc a (a+w) ≤ s.arc a b ⊔ p.arc a b := (p.mono le_rfl ab).trans le_sup_right
  exact (h.mode a).mono t.1

theorem slice_shift (s : CircleNet) (a b : ℝ) :
    s.slice (a+s.period) (b+s.period) = s.slice a b := by
  ext x
  rw [mem,mem]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · rintro ⟨k,hk,gk⟩
    refine ⟨k-1,?_⟩
    unfold lift at *
    rw [Int.cast_sub,Int.cast_one]
    constructor <;> linarith
  · rintro ⟨k,hk,gk⟩
    refine ⟨k+1,?_⟩
    unfold lift at *
    rw [Int.cast_add,Int.cast_one]
    constructor <;> linarith

theorem arc_shift (s : CircleNet) (a b : ℝ) :
    s.arc (a+s.period) (b+s.period) = s.arc a b := by rw [arc,arc,s.slice_shift]

theorem slice_period (s : CircleNet) : s.slice 0 s.period = s.active := by
  refine Finset.Subset.antisymm (s.slice_sub ..) (fun x hx ↦ ?_)
  obtain ⟨k,⟨h,g⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico s.pos (s.coord x) 0
  rw [zsmul_eq_mul] at h g
  refine s.mem.mpr ⟨hx,-k,?_⟩
  rw [lift,Int.cast_neg,neg_mul,← sub_eq_add_neg]
  exact ⟨h,by simpa only [zero_add] using g⟩

end Onsiteability.CircleNet
