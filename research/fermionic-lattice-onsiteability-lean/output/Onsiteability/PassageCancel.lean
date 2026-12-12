import Onsiteability.PassageCollar

/-! # Cancelling the measured relative degree on the enlarged target interval -/

noncomputable section
namespace Onsiteability.Passage.Bridge
open OddEndpoint RegularNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {p : Passage} {a b : Restriction B} {i t j : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Reading s f a i) (y : p.Reading s f b t)
  {q : Collar p.d p.D p.r p.c} {V : G →* U} {A : Finset Site} {χ : B → B → Bit}
include h x y

theorem cancel_target
    (w : ∀ g k, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) (χ g k))
    (hs : A ⊆ p.d.belt p.D p.r) (hp : q.add = partialNet B A)
    (hv : Onsite e (p.d.inside.sup q.add) V) (P : SlotPath p.d p.D p.r p.I A t.split)
    (eq : ∀ g k, (p.larger q).op (b.backed q.result s V) j g k =
      p.op b t g k * cord χ (mode 1 P.i) (mode 1 P.k) g k) (g k : B) :
    EndDegree ((p.larger q).region 30 p.a p.a)
      ((p.larger q).difference (a.backed q.result s V) (b.backed q.result s V) i j C g k) 1 := by
  have sep := (p.larger q).ends (by decide : 30 ≤ 100) (by decide : 30 ≤ 100)
  have m (u : Site) (hu : u ∈ A) : mode 1 u ∈ (p.d.inside.sup q.add).1 :=
    (SlotPath.all_le hp hs hu).1 (by simp [slot])
  have l : mode 1 P.i ∈ ((p.larger q).region 30 p.a p.a).1 :=
    ((p.larger q).end_le_30 p.a).1
      ((SlotPath.end_le hp hs P.start.1 P.start.2).1 (by simp [slot]))
  have r : mode 1 P.k ∈ ((p.larger q).region 30 p.b p.b).1 :=
    ((p.larger q).end_le_30 p.b).1
      ((SlotPath.end_le hp hs P.finish.1 P.finish.2).1 (by simp [slot]))
  have loc := power_local (pair_local (R := p.d.inside.sup q.add)
    (m _ P.start.1) (m _ P.finish.1)) (χ g k)
  have old : LocalEven (p.d.inside.sup p.n) (p.op b t g k) := by
    have f := (y.factors.interval_range g k).localEven
    rw [y.cut,y.cell] at f
    exact f
  have c : Commute (p.op b t g k) (cord χ (mode 1 P.i) (mode 1 P.k) g k) :=
    old.commute loc (Prod.disjoint_iff.mp q.disjoint)
  have u := (cord_degree sep l r (χ g k)).mul (h.degree_grow q s x y w g k)
  have bit : χ g k * χ g k = 1 := by rcases bit_cases (χ g k) with a|a <;> simp [a]
  rw [bit] at u
  rw [difference,eq,h.lifted_grow q s x.cut hv i,c.eq,mul_assoc]
  exact u

end Onsiteability.Passage.Bridge
