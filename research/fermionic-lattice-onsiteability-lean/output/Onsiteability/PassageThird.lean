import Onsiteability.PassageLiftDegree

/-! # Relative two-cochain and the change of the third measurement -/

noncomputable section
namespace Onsiteability.Passage.Bridge
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {p : Passage} {a b : Restriction B} {i t : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Input s f a i) (y : p.Input s f b t)
  {l r : B → U} (div : ∀ g, p.Division (p.part C g) (l g) (r g))

include h x y in
theorem relative_degree :
    ∃! χ : B → B → Bit, ∀ g k,
      EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) (χ g k) := by
  choose L R d using fun g ↦ p.division (h.circuit g)
  have e (g k : B) : ∃ u, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) u := by
    obtain ⟨_,_,q,v⟩ := h.split_difference_input x y d g k
    rw [v]
    exact (q.degree (p.ends (by decide) (by decide))).exists
  choose χ q using e
  exact ⟨χ,q,fun c w ↦ funext fun g ↦ funext fun k ↦ (w g k).unique (q g k)⟩

include h x y in
theorem target_associator (g k m : B) :
    gamma (lifts a.disk (p.part C)) (p.op b t) g k m = gamma b.disk (p.op b t) g k m := by
  have v := (x.disk g).move (by decide) (y.on_arc k m) (by decide)
  have u : act (lifts a.disk (p.part C) g) (p.op b t k m) = act (b.disk g) (p.op b t k m) := by
    rw [lifts,h.change,← act_act,← act_act]
    exact Subtype.ext (p.cutoff_agrees (h.circuit g) (by decide : (1+1)+1 ≤ 10)
      (show LocalEven _ _ from v).1)
  rw [gamma,gamma,u]

include h x y div in
theorem third_change {χ : B → B → Bit}
    (q : ∀ g k, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) (χ g k))
    (g k m : B) {u v : U} {d : Bit}
    (pair : EndpointPair (p.d.endRegion p.D p.r p.c p.a) (p.d.endRegion p.D p.r p.c p.b) u v)
    (eq : gamma a.disk (p.op a i) g k m = u*v)
    (deg : EndDegree (p.d.endRegion p.D p.r p.c p.a) (u*v) d) :
    EndDegree (p.region 31 p.a p.a) (gamma b.disk (p.op b t) g k m)
      (d * binaryBoundary χ g k m) := by
  let D := lifts a.disk (p.part C)
  let O := lifted a.disk (p.op a i) (p.part C)
  have E := h.split_difference_input x y div
  have a₁ := p.identity.degree (by decide) (E g k) (q g k)
  rw [one_act] at a₁
  have a₂ := (x.new_interval div g k).degree (by decide) (E (g*k) m) (q (g*k) m)
  have f : p.Motion 2 (D g) := (div g).motion.mul (x.disk g)
  have a₃ := f.degree (by decide) (E k m) (q k m)
  have a₄ := (f.conj (x.new_interval div k m)).degree (by decide) (E g (k*m)) (q g (k*m))
  have z := x.lifted_degree div g k m pair eq deg
  rw [← h.target_associator x y,p.difference_eq a b i t C,gamma_change D O (p.difference a b i t C),
    show d * binaryBoundary χ g k m =
      χ g k * χ (g*k) m * d * (χ k m * χ g (k*m))⁻¹ by unfold binaryBoundary; ac_rfl]
  exact ((a₁.mul a₂).mul z).mul (a₃.mul a₄).inv

end Onsiteability.Passage.Bridge
