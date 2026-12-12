import Onsiteability.PassageDegree

/-! # Closedness of the relative two-cochain for different disk lifts -/

noncomputable section
namespace Onsiteability.Passage.Bridge
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {p : Passage} {a b : Restriction B} {i t : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Reading s f a i) (y : p.Reading s f b t)
  {l r : B → U} (div : ∀ g, p.Division (p.part C g) (l g) (r g))
include h x y div

theorem closed {χ : B → B → Bit}
    (q : ∀ g k, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) (χ g k)) :
    OddEndpoint.Closed χ := by
  intro g k m
  let D := lifts a.disk (p.part C)
  let O := lifted a.disk (p.op a i) (p.part C)
  have E := h.split_difference x y div
  have a₁ := p.identity.degree (by decide) (E g k) (q g k)
  rw [one_act] at a₁
  have a₂ := (x.new_interval div g k).degree (by decide) (E (g*k) m) (q (g*k) m)
  have d := x.new_disk div g
  have a₃ := d.degree (by decide) (E k m) (q k m)
  have a₄ := (d.conj (x.new_interval div k m)).degree (by decide)
    (E g (k*m)) (q g (k*m))
  obtain ⟨L,R,w⟩ := x.lifted_even div g k m
  have z : EndDegree (p.region 31 p.a p.a) (gamma D O g k m) 1 :=
    degree_even (j := 14) L R (by decide) w
  have t' := degree_even (y.left_gamma g k m) (y.right_gamma g k m) (by decide)
    (h.target_gamma x y g k m).symm
  rw [p.difference_eq a b i t C,gamma_change D O (p.difference a b i t C)] at t'
  have v := ((a₁.mul a₂).mul z).mul (a₃.mul a₄).inv
  have u := v.unique t'
  rw [mul_one] at u
  exact mul_inv_eq_one.mp u

omit div in
theorem relative_cocycle :
    ∃! χ : B → B → Bit, OddEndpoint.Closed χ ∧
      ∀ g k, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) (χ g k) := by
  choose l r d using fun g ↦ p.division (h.circuit g)
  have e (g k : B) : ∃ u, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) u := by
    obtain ⟨_,_,q,v⟩ := h.split_difference x y d g k
    rw [v]
    exact (q.degree (p.ends (by decide) (by decide))).exists
  choose χ q using e
  refine ⟨χ,⟨h.closed x y d q,q⟩,fun c w ↦ ?_⟩
  funext g k
  exact (w.2 g k).unique (q g k)

end Onsiteability.Passage.Bridge
