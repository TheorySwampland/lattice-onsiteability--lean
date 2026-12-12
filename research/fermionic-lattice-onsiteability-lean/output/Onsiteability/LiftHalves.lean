import Onsiteability.PassageLift

/-! # The transformed full interval and both half supports -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {p : Passage}
section
variable {j k : ℕ} {x y a b : U}

theorem Local.remainder (m : p.Local j p.mid p.b (x⁻¹*y))
    (h : p.Local j p.mid p.b (a⁻¹*b)) (w : p.Motion k a)
    (l : j+1 ≤ 1000) (t : k ≤ 12) :
    p.Local (j+1) p.mid p.b ((x*a)⁻¹*(y*b)) := by
  have v := (w.inv.move t m l).mul (h.raise (Nat.le_succ j))
  rw [show act a⁻¹ (x⁻¹*y)*(a⁻¹*b) = (x*a)⁻¹*(y*b) by unfold act; group] at v
  exact v

end

namespace Reading
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {f : Family G} {A : Restriction B} {i : IntervalChoice B}
  (x : p.Reading s f A i) {w u v : B → U} (t : ∀ g, p.Division (w g) (u g) (v g))
include x t

theorem new_disk (g : B) : p.Motion 2 (lifts A.disk w g) := (t g).motion.mul (x.disk g)

theorem new_interval (g h : B) :
    p.Motion 7 (lifted A.disk (p.op A i) w g h) :=
  ((x.prefix_motion t g h).mul (x.interval g h)).mul (t (g*h)).motion.inv

theorem new_local (g h : B) : p.Local 12 p.a p.b (lifted A.disk (p.op A i) w g h) :=
  ((((t g).whole.raise (by decide : 11 ≤ 12)).mul
    ((x.disk g).move (by decide) (t h).whole (by decide))).mul
    ((x.on_arc g h).raise (by decide))).mul ((t (g*h)).whole.inv.raise (by decide))

theorem new_left (g h : B) : p.Local 12 p.a p.mid (lifted A.disk i.leftPart u g h) :=
  ((((t g).left.raise (by decide : 11 ≤ 12)).mul
    ((x.disk g).move (by decide) (t h).left (by decide))).mul
    ((x.first g h).raise (by decide))).mul ((t (g*h)).left.inv.raise (by decide))

theorem new_right (g h : B) :
    p.Local 15 p.mid p.b ((lifted A.disk i.leftPart u g h)⁻¹*lifted A.disk (p.op A i) w g h) := by
  have y (a : B) : p.Local 11 p.mid p.b ((u a)⁻¹*w a) := by
    rw [(t a).eq,inv_mul_cancel_left]
    exact (t a).right
  have a₁ := (y g).raise (by decide : 11 ≤ 12)
  have a₂ := (x.disk g).move (by decide) (y h) (by decide)
  rw [act_mul,act_inv] at a₂
  have a₃ : p.Local 13 p.mid p.b ((i.leftPart g h)⁻¹*p.op A i g h) := by
    rw [op,(x.factors.2.2 g h).2.2.2,inv_mul_cancel_left]
    exact (x.last g h).raise (by decide)
  have a₄ : p.Local 14 p.mid p.b (((u (g*h))⁻¹)⁻¹*(w (g*h))⁻¹) := by
    rw [(t (g*h)).eq,inv_inv,mul_inv_rev,← mul_assoc]
    change p.Local 14 p.mid p.b (act (u (g*h)) (v (g*h))⁻¹)
    exact (((t (g*h)).lm.move (by decide) (t (g*h)).right.inv (by decide))).raise (by decide)
  have q := a₁.remainder a₂ ((x.disk g).conj (t h).lm) (by decide) (by decide)
  have r := q.remainder a₃ (x.first_move g h) (by decide) (by decide)
  exact r.remainder a₄ (t (g*h)).lm.inv (by decide) (by decide)

end Reading
end Onsiteability.Passage
