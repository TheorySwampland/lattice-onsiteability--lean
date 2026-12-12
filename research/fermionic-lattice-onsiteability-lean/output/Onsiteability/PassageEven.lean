import Onsiteability.PassageRatio

/-! # Comparison after the relative endpoint factors have become even -/

noncomputable section
namespace Onsiteability.Passage.Bridge
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {p : Passage} {a b : Restriction B} {i t : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Reading s f a i) (y : p.Reading s f b t)

include h x y in
theorem split_even (deg : ∀ g k, EndDegree (p.region 30 p.a p.a)
    (p.difference a b i t C g k) 1) :
    ∃ P Q : B → B → U, (∀ g k, p.Local 30 p.a p.a (P g k)) ∧
      (∀ g k, p.Local 30 p.b p.b (Q g k)) ∧
      p.op b t = adjusted (lifted a.disk (p.op a i) (p.part C)) (fun g k ↦ P g k * Q g k) := by
  choose l r v using fun g ↦ p.division (h.circuit g)
  choose P Q pair eq using h.split_difference x y v
  have m (g k : B) := ((pair g k).even_iff (p.ends (by decide) (by decide))).mp
    (eq g k ▸ deg g k)
  refine ⟨P,Q,fun g k ↦ (m g k).1,fun g k ↦ (m g k).2,?_⟩
  funext g k
  exact mul_inv_eq_iff_eq_mul.mp (eq g k)

include h x y in
theorem even_phase (deg : ∀ g k, EndDegree (p.region 30 p.a p.a)
    (p.difference a b i t C g k) 1) :
    ∃ z : B → B → B → Phase, ∀ g h k l, t.four b p.D p.r p.I g h k l =
      phase (d3 z g h k l) * i.four a p.D p.r p.I g h k l := by
  obtain ⟨P,Q,lp,rq,eq⟩ := h.split_even x y deg
  choose u v hv using fun g ↦ p.division (h.circuit g)
  let D := lifts a.disk (p.part C)
  let O := lifted a.disk (p.op a i) (p.part C)
  let L := lifted a.disk i.leftPart u
  let R := fun g k ↦ (L g k)⁻¹ * O g k
  let γ := liftedLeft a.disk (p.op a i) i.gammaL (p.part C) u
  let μ := redefine D O γ P
  let L' := adjusted L P
  let R' := adjusted R Q
  have d := x.new_disk hv
  have o := x.new_interval hv
  have e := x.lifted_even hv
  obtain ⟨z,vz,m⟩ := compare_pair d o e lp rq eq (h.target_gamma x y)
    y.left_gamma y.right_gamma
  have l (g k : B) : p.Local 30 p.a p.mid (L' g k) :=
    (lp g k).first.mul ((x.new_left hv g k).raise (by decide))
  have r (g k : B) : p.Local 30 p.mid p.b (R' g k) :=
    (rq g k).last.mul ((x.new_right hv g k).raise (by decide))
  have fact (g k : B) : p.op b t g k = L' g k * R' g k := by
    have c := (rq g k).after (x.new_left hv g k) (by decide) (by decide)
    rw [eq]
    change P g k * Q g k * O g k = P g k * L g k * (Q g k * R g k)
    have z : Commute (Q g k) (L g k) := c
    rw [← interchange z]
    unfold R
    rw [mul_inv_cancel_left]
  have zδ := h.alternate_delta x y l r fact
  have q (g k n w : B) :
      ratio D (p.op b t) L' μ g k n w = nu D (p.op b t) L' μ g k n w := by
    have f := ((d g).mul (d k)).move (by decide) (r n w) (by decide)
    exact ratio_nu _ _ _ _ R' g k n w (fact n w)
      ((m g k (n*w)).before f (by decide) (by decide)).symm
  refine ⟨z,fun g k n w ↦ ?_⟩
  have central : Commute (ratio D O L γ g k n w) (targetChange O P g k n w) := by
    obtain ⟨c,hc⟩ := IntervalChoice.four_scalar p.hd p.hi x.agrees x.boundary x.factors x.even g k n w
    have m₀ : ratio D O L γ g k n w = phase c := (x.lifted_ratio hv g k n w).trans hc
    rw [m₀]
    exact phase_central _ _
  have aux : nu D (p.op b t) L' μ g k n w = i.four a p.D p.r p.I g k n w := by
    rw [← q,eq]
    exact (remove_ratio d o rq l m P g k n w).trans
      ((change_ratio d o e lp (x.new_right hv) g k n w central).trans (x.lifted_ratio hv g k n w))
  rw [← h.target_four x y,nu_eq_of_delta t.gammaL zδ,vz,nu_rephase phase phase_central]
  exact congrArg (phase (d3 z g k n w) * ·) aux

end Onsiteability.Passage.Bridge
