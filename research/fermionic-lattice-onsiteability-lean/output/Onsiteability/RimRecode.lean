import Onsiteability.RimProduct
import Onsiteability.BosonQCA

/-!
# Recoding a shift by a simultaneous swap of local boson algebras

Measure the two actions in a single circle containing both presentations.
The swap preserves every site algebra of this union and is even.
-/

noncomputable section
namespace Onsiteability

theorem Geometric.join {t m : Site → Region} (ht : Geometric t) (hm : Geometric m) :
    Geometric (t ⊔ m) := fun i ↦ (ht i).sup (hm i)

theorem BosonChange.motion {A : Finset Site} {t m : Site → Region} {w u : U} {j : ℕ}
    (hw : BosonChange w) (ht : Geometric t) (hm : Geometric m)
    (x : ∀ i ∈ A, Carries w (t i) (m i) ∧ Carries w (m i) (t i))
    (q : Bidirectional t A j u) : Bidirectional m A j (act w u) := by
  have f := fun i h ↦ (x i h).1
  have b := fun i h ↦ (x i h).2
  refine ⟨hw.maps_even (Carries.aggregate f) q.localEven,
    hw.spreads ht hm f b q.localEven q.forward,?_⟩
  rw [show (act w u)⁻¹ = act w u⁻¹ by simp [act,mul_assoc]]
  exact hw.spreads ht hm f b q.localEven.inv q.backward

namespace Tangent
variable {n : ℕ} {t m : Site → Region} {pn : 0 < n} {h : Geometric t}
  {u w : U} {a : ℚ}

theorem RimRealizes.recode (z : RimRealizes h pn 1 u a) (hn : threshold 8 ≤ n)
    (hm : Geometric m) (hw : BosonChange w) (l : LocalEven ((rim n).sup (t ⊔ m)) w)
    (f : ∀ i ∈ rim n, Carries w (t i) (m i) ∧ Carries w (m i) (t i)) :
    RimRealizes hm pn 1 (act w u) a := by
  have g := h.join hm
  let s := belt n 1 g pn
  have p : Spreads (t ⊔ m) (rim n) 1 w := by
    intro i hi X hx
    have c := (f i hi).1.sup (f i hi).2
    rw [sup_comm (m i) (t i)] at c
    exact ⟨_,g.center i le_rfl,c X hx⟩
  have r : s.Range w 8 := one_step g pn hn ⟨l,p,by rwa [hw.inverse]⟩
  have y := hw.motion h hm f z.1
  have v := one_step hm pn hn y
  have u' := z.extend hn (by decide) g (fun _ ↦ le_sup_left)
  have v' := one_step g pn hn (y.extend hm g (fun _ ↦ le_sup_right) (Finset.Subset.refl _))
  have p' : 384 ≤ s.period := rim_length hn
  have ur : s.Range u 8 := by simpa only [Nat.cast_one,mul_one] using u'.2.1
  refine ⟨y,by simpa only [Nat.cast_one,mul_one] using v,fun x ↦ ?_⟩
  have eq : s.flow u 8 x = a := by simpa only [Nat.cast_one,mul_one] using u'.2.2 x
  rw [Nat.cast_one,mul_one,← v.subnet v' y.localEven (by norm_num) (rim_period hn)
    (rim_period hn) (Finset.Subset.refl _) (fun _ ↦ le_sup_right) (fun _ _ ↦ rfl),
    ← v'.scale (by norm_num) (by norm_num : (8:ℝ) ≤ 3*8) (by change 8*(3*8) ≤ s.period; linarith),
    r.flow_act ur (by norm_num) (by linarith),eq]

end Tangent
end Onsiteability
