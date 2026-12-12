import Onsiteability.CarrierExtension
import Onsiteability.PlainPrimitive
import Onsiteability.CapSpread

/-!
# Products of sparse shifts measured in one common rim algebra

The physical radius j and the lifted width 8j are tracked separately.
Nothing here asserts a bounded-depth circuit for a shift of nontrivial index.
-/

noncomputable section
namespace Onsiteability.Tangent

variable {n r R j k : ℕ} {t m : Site → Region} {pn : 0 < n} {h : Geometric t}
  {u v : U} {a b : ℚ} {w : ℝ}

theorem frame_mono (e : r ≤ R) : frame n r ⊆ frame n R := by
  refine Finset.sdiff_subset_sdiff (Finset.Subset.refl _) fun x hx ↦ ?_
  rw [mem_inset] at hx ⊢
  omega

theorem on_belt (ht : Geometric t) (p : 0 < n) (hr : 2*r ≤ n)
    (l : LocalEven ((frame n r).sup t) u) (q : Bidirectional t (square n) j u)
    (e : 8*(j:ℝ) ≤ w) : (belt n r ht p).Range u w := by
  have step := belt_step ht p hr j
  have sub : frame n r ⊆ square n := Finset.sdiff_subset
  exact ⟨Cut.preserves_even l.2,step.propagate e ht l (q.forward.shrink sub),
    step.propagate e ht l.inv (q.backward.shrink sub)⟩

theorem rim_length (hn : threshold 8 ≤ n) : 384 ≤ (disk n).circumference := by
  have a : (800:ℝ) ≤ n := by exact_mod_cast rim_room hn
  change 384 ≤ 2*Real.pi*n
  nlinarith [Real.two_le_pi]

def RimRealizes (h : Geometric t) (pn : 0 < n) (j : ℕ) (u : U) (a : ℚ) : Prop :=
  Bidirectional t (rim n) j u ∧ (belt n 1 h pn).Range u (8*j) ∧
    ∀ x, (belt n 1 h pn).flow u (8*j) x = a

namespace RimRealizes

theorem extend (z : RimRealizes h pn j u a) (hn : threshold 8 ≤ n) (hj : j ≤ 3)
    (hm : Geometric m) (le : ∀ i, t i ≤ m i) : RimRealizes hm pn j u a := by
  have b := z.1.extend h hm le (Finset.Subset.refl _)
  have p : 16*(8*(j:ℝ)) ≤ (disk n).circumference := by
    have : (j:ℝ) ≤ 3 := by exact_mod_cast hj
    linarith [rim_length hn]
  have q := on_belt hm pn (by have := rim_room hn; omega : 2*1 ≤ n) b.localEven
    (b.extend hm hm (fun _ ↦ le_rfl) Finset.sdiff_subset) le_rfl
  exact ⟨b,q,fun x ↦ (z.2.1.subnet q z.1.localEven (by positivity) p p
    (Finset.Subset.refl _) le (fun _ _ ↦ rfl) x).trans (z.2.2 x)⟩

theorem inverse (z : RimRealizes h pn 1 u a) (hn : threshold 8 ≤ n) :
    RimRealizes h pn 1 u⁻¹ a⁻¹ := by
  refine ⟨z.1.inv,z.2.1.inv,fun x ↦ ?_⟩
  rw [z.2.1.flow_inv (by norm_num) (by simp only [Nat.cast_one,mul_one]; exact rim_period hn),z.2.2]

theorem mul (z : RimRealizes h pn j u a) (y : RimRealizes h pn k v b)
    (hn : threshold 8 ≤ n) (hj : j+k ≤ 3) : RimRealizes h pn (j+k) (u*v) (a*b) := by
  have p : 8*(8*(j:ℝ)+8*k) ≤ (disk n).circumference := by
    have : (j:ℝ)+k ≤ 3 := by exact_mod_cast hj
    linarith [rim_length hn]
  refine ⟨z.1.mul y.1 h,?_⟩
  rw [Nat.cast_add,mul_add]
  refine ⟨z.2.1.compose y.2.1 (by positivity) (by positivity),fun x ↦ ?_⟩
  rw [z.2.1.product y.2.1 (by positivity) (by positivity) p,z.2.2,y.2.2]

theorem widen (z : RimRealizes h pn j u a) (hn : threshold 8 ≤ n) (hj : j ≤ 3) :
    RimRealizes h pn 3 u a := by
  have g : 8*(j:ℝ) ≤ 8*↑(3:ℕ) := by gcongr
  have p : 8*(8*↑(3:ℕ)) ≤ (disk n).circumference := by
    push_cast
    linarith [rim_length hn]
  exact ⟨z.1.widen hj,z.2.1.widen g,fun x ↦
    (z.2.1.scale (by positivity) g p x).trans (z.2.2 x)⟩

theorem one (h : Geometric t) (pn : 0 < n) (hn : threshold 8 ≤ n) :
    RimRealizes h pn 3 1 1 := by
  have p : 6*(8*↑(3:ℕ)) ≤ (disk n).circumference := by
    push_cast
    linarith [rim_length hn]
  exact ⟨(Bidirectional.identity h).widen (by decide),
    CircleNet.range_one _ (by norm_num),CircleNet.flow_one (by norm_num) p⟩

end RimRealizes
end Onsiteability.Tangent
