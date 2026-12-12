import Onsiteability.PassageQuotient

/-! # The endpoint degree of the quotient after changing disk lifts -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {p : Passage} {j : ℕ} {u v w : U} {d : Bit}

theorem Motion.member (m : p.Motion j v) (hj : j ≤ 12) {x : ℝ}
    (h : u.val ∈ localAlg (p.region 30 x x)) :
    (act v u).val ∈ localAlg (p.region 31 x x) :=
  m.map hj (by decide) h

theorem Motion.degree (m : p.Motion j v) (hj : j ≤ 12)
    (e : ∃ x y, EndpointPair (p.region 30 p.a p.a) (p.region 30 p.b p.b) x y ∧ u = x*y)
    (k : EndDegree (p.region 30 p.a p.a) u d) :
    EndDegree (p.region 31 p.a p.a) (act v u) d := by
  obtain ⟨x,y,f,rfl⟩ := e
  have b : Bidirectional p.n p.d.inside _ v := m
  exact k.pair_transport (p.ends (by decide) (by decide)) (p.ends (by decide) (by decide))
    f.1 f.2.1 (Cut.preserves_even b.localEven.2) (m.member hj f.1) (m.member hj f.2.1)

theorem identity (p : Passage) : p.Motion 0 1 := by
  rw [Motion,zero_mul]
  exact Bidirectional.identity p.geo

theorem degree_even (l : p.Local j p.a p.a u) (r : p.Local j p.b p.b v)
    (b : j ≤ 31) (e : w = u*v) : EndDegree (p.region 31 p.a p.a) w 1 := by
  rw [e,EndDegree.left_iff (p.ends (by decide : 31 ≤ 100) (by decide : 31 ≤ 100))
    (show LocalEven _ _ from r.raise b).1]
  exact EndDegree.even (l.raise b)

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {a b : Restriction B} {i t : IntervalChoice B} {C : B → Circuit}

def difference (p : Passage) (a b : Restriction B) (i t : IntervalChoice B) (C : B → Circuit)
    (g k : B) := p.op b t g k * (lifted a.disk (p.op a i) (p.part C) g k)⁻¹

theorem difference_eq (p : Passage) (a b : Restriction B) (i t : IntervalChoice B) (C : B → Circuit) :
    p.op b t = fun x y ↦ p.difference a b i t C x y * lifted a.disk (p.op a i) (p.part C) x y := by
  funext x y
  rw [difference,inv_mul_cancel_right]

namespace Bridge
section
variable (h : p.Bridge a b C) (x : p.Input s f a i) (y : p.Input s f b t)
  {l r : B → U} (div : ∀ g, p.Division (p.part C g) (l g) (r g))
include h x y div

theorem split_difference_input (g k : B) :
    ∃ u v, EndpointPair (p.region 30 p.a p.a) (p.region 30 p.b p.b) u v ∧
      p.difference a b i t C g k = u*v := by
  have m := (y.interval g k).mul (x.new_interval div g k).inv
  have s : Disjoint (patch p.d.inside (p.sites 30 p.a p.a) ((2+7)*(p.r*p.r)))
      (p.sites 30 p.b p.b) :=
    (p.separate (by decide : 30+1 ≤ 100) (by decide : 30 ≤ 100)
      (by linarith [p.room.1,p.room.2.1,p.pos] : p.a+200*p.w ≤ p.b)
      (by linarith [p.room.2.2,p.pos] : p.b+200*p.w ≤ p.a+p.D.circumference)).mono_left
        (p.grow_sites 30 (by decide) (by decide : 2+7 ≤ 12) p.a p.a)
  have v := h.difference_support_input x y div g k
  unfold region at v
  rw [← Finset.sup_union] at v
  exact Cut.patch_factor p.geo (p.sub _ _ _) s m v

end

variable (h : p.Bridge a b C) (x : p.Reading s f a i) (y : p.Reading s f b t)
  {l r : B → U} (div : ∀ g, p.Division (p.part C g) (l g) (r g))
include h x y div

theorem split_difference (g k : B) :
    ∃ u v, EndpointPair (p.region 30 p.a p.a) (p.region 30 p.b p.b) u v ∧
      p.difference a b i t C g k = u*v :=
  h.split_difference_input x.input y.input div g k

end Bridge
end Onsiteability.Passage
