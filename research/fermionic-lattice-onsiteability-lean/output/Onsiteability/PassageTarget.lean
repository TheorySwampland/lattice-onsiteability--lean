import Onsiteability.PassageAgreement

/-! # The target formulas can be evaluated with the auxiliary disk -/

noncomputable section
namespace Onsiteability.Passage.Bridge
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {p : Passage} {a b : Restriction B} {i j : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Reading s f a i) (y : p.Reading s f b j)
include h x y

theorem target_gamma (g k l : B) :
    j.gammaL g k l * j.gammaR g k l =
      gamma (lifts a.disk (p.part C)) (p.op b j) g k l := by
  have z := h.agree x g (by decide) (y.on_arc k l)
  rw [gamma,z]
  exact (y.even g k l).1.symm

theorem target_four :
    nu (lifts a.disk (p.part C)) (p.op b j) j.leftPart j.gammaL = j.four b p.D p.r p.I := by
  funext g k l m
  have q := h.agree x g (by decide) (y.on_arc k l)
  have z := h.agree x g (by decide) (y.left_gamma k l m).first.all_first
  have v := h.agree x (g*k) (by decide) (y.first l m).all_first
  have u := h.agree_pair x g k (by decide) (y.on_arc l m)
  have w := h.agree_pair x g k (by decide) (y.first l m).all_first
  unfold H at u w
  rw [nu,numerator,denominator,delta,q,z,u,w,← act_act (p.op b j g k),v,act_act]
  rfl

end Onsiteability.Passage.Bridge
