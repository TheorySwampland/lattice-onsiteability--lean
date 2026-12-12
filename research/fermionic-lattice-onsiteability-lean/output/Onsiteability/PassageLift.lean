import Onsiteability.PassageEdge

/-! # The reference lift and its transformed left phase in physical coordinates -/

noncomputable section
namespace Onsiteability.Passage.Reading
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {p : Passage} {s : Section e} {f : Family G} {a : Restriction B} {i : IntervalChoice B}
  (x : p.Reading s f a i) {b u v : B → U} (t : ∀ g, p.Division (b g) (u g) (v g))
include x t

theorem prefix_motion (g h : B) : p.Motion 4 (prefixOp a.disk b g h) :=
  (t g).motion.mul ((x.disk g).conj (t h).motion)

theorem lifted_even (g h k : B) :
    let O := p.op a i
    SeparatedProduct (p.region 14 p.a p.a) (p.region 14 p.b p.b)
      (gamma (lifts a.disk b) (lifted a.disk O b) g h k)
      (liftedLeft a.disk O i.gammaL b u g h k) (liftedLeft a.disk O i.gammaR b v g h k) := by
  have m := x.prefix_motion t g h
  have l := x.edge_left (t k).first g h k
  have r := x.edge_right (t k).last g h k
  refine ⟨m.move (by decide) l (by decide),m.move (by decide) r (by decide),?_⟩
  have q := ((x.F_motion g h).move (by decide) (t k).right (by decide))
  have y := ((x.H_motion g h).move (by decide) (t k).left (by decide))
  have a₁ := ((x.left_gamma g h k).before q (by decide) (by decide)).symm
  have a₂ := r.after y (by decide) (by decide)
  rw [lifted_gamma,(t k).eq,edge_split _ _ _ _ g h k (x.even g h k).1.symm a₁ a₂,act_mul]
  rfl

theorem lifted_ratio (g h k l : B) :
    let O := p.op a i
    ratio (lifts a.disk b) (lifted a.disk O b) (lifted a.disk i.leftPart u)
      (liftedLeft a.disk O i.gammaL b u) g h k l = i.four a p.D p.r p.I g h k l := by
  obtain ⟨z,hz,_⟩ := IntervalChoice.four_unique p.hd p.hi x.agrees x.boundary x.factors x.even
  have base := IntervalChoice.base_equations p.hd p.hi x.agrees x.factors x.even hz
  have d := x.disk g
  have f₁ := (x.F_motion g h).move (by decide) (t k).right (by decide)
  have h₁ := (x.H_motion g h).move (by decide) (t k).right (by decide)
  have r := (x.right_motion g h k).move (by decide)
    ((x.disk (g*(h*k))).move (by decide) (t l).left (by decide)) (by decide)
  have p₁ := (d.conj (x.interval h k)).move (by decide)
    (x.edge_left (t l).first g (h*k) l) (by decide)
  have p₂ := d.move (by decide) (x.edge_left (t l).first h k l) (by decide)
  have p₃ := (x.interval g h).move (by decide) (x.edge_left (t l).first (g*h) k l) (by decide)
  rw [hz]
  exact base.lifts_at phase_central g h k l (b := b) (u := u) (t k).eq (x.even g h k).1.symm
    ((x.right_gamma g h k).after r (by decide) (by decide))
    (p₁.before h₁ (by decide) (by decide)).symm
    (p₂.before h₁ (by decide) (by decide)).symm
    (p₃.before f₁ (by decide) (by decide)).symm

end Onsiteability.Passage.Reading
