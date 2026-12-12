import Onsiteability.PassageJoint

/-! # Factor the transformed associator under an even endpoint change -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {p : Passage} {j k : ℕ} {u v w : U}

theorem Motion.pair (m : p.Motion k w) (hk : k ≤ 12)
    (h : p.Local 30 p.a p.a u) (t : p.Local 30 p.b p.b v) :
    SeparatedProduct (p.region 31 p.a p.a) (p.region 31 p.b p.b)
      (act w (u*v)) (act w u) (act w v) :=
  ⟨m.move hk h (by decide),m.move hk t (by decide),act_mul _ _ _⟩

variable {B : Type} [Group B] {T : B → U} {O P Q : B → B → U}
  {γ β : B → B → B → U}

theorem pair_change
    (d : ∀ g, p.Motion 2 (T g)) (o : ∀ g h, p.Motion 7 (O g h))
    (e : ∀ g h k, SeparatedProduct (p.region 14 p.a p.a) (p.region 14 p.b p.b)
      (gamma T O g h k) (γ g h k) (β g h k))
    (l : ∀ g h, p.Local 30 p.a p.a (P g h)) (r : ∀ g h, p.Local 30 p.b p.b (Q g h))
    (g h k : B) :
    SeparatedProduct (p.region 31 p.a p.a) (p.region 31 p.b p.b)
      (gamma T (adjusted O (fun a b ↦ P a b * Q a b)) g h k)
      (redefine T O γ P g h k) (redefine T O β Q g h k) := by
  have sep := p.ends (by decide : 31 ≤ 100) (by decide : 31 ≤ 100)
  have x := p.identity.pair (by decide) (l g h) (r g h)
  rw [one_act,one_act,one_act] at x
  have y := (o g h).pair (by decide) (l (g*h) k) (r (g*h) k)
  have z := (d g).pair (by decide) (l h k) (r h k)
  have m := ((d g).conj (o h k)).pair (by decide) (l g (h*k)) (r g (h*k))
  obtain ⟨a,b,c⟩ := e g h k
  have w : SeparatedProduct (p.region 31 p.a p.a) (p.region 31 p.b p.b)
      (gamma T O g h k) (γ g h k) (β g h k) :=
    ⟨Local.raise a (by decide),Local.raise b (by decide),c⟩
  rw [show adjusted O (fun a b ↦ P a b * Q a b) =
    fun a b ↦ (P a b * Q a b) * O a b by rfl,gamma_change T O (fun a b ↦ P a b * Q a b)]
  exact ((x.mul sep y).mul sep w).mul sep ((z.mul sep m).inv sep)

theorem compare_pair {O' : B → B → U} {γ' β' : B → B → B → U}
    (d : ∀ g, p.Motion 2 (T g)) (o : ∀ g h, p.Motion 7 (O g h))
    (e : ∀ g h k, SeparatedProduct (p.region 14 p.a p.a) (p.region 14 p.b p.b)
      (gamma T O g h k) (γ g h k) (β g h k))
    (l : ∀ g h, p.Local 30 p.a p.a (P g h)) (r : ∀ g h, p.Local 30 p.b p.b (Q g h))
    (eq : O' = adjusted O (fun a b ↦ P a b * Q a b))
    (e' : ∀ g h k, γ' g h k * β' g h k = gamma T O' g h k)
    (l' : ∀ g h k, p.Local 1 p.a p.a (γ' g h k))
    (r' : ∀ g h k, p.Local 1 p.b p.b (β' g h k)) :
    ∃ z : B → B → B → Phase, γ' = rephase phase z (redefine T O γ P) ∧
      ∀ g h k, p.Local 1 p.a p.a (redefine T O γ P g h k) := by
  subst O'
  have f (g h k : B) := pair_change d o e l r g h k
  have v (g h k : B) := separated_factor_phase (p.ends (by decide) (by decide))
    (f g h k).1 (f g h k).2.1 (Local.raise (l' g h k) (by decide))
    (Local.raise (r' g h k) (by decide)) ((f g h k).2.2.symm.trans (e' g h k).symm)
  choose z hz using fun g h k ↦ (v g h k).exists
  refine ⟨z,funext fun g ↦ funext fun h ↦ funext fun k ↦ (hz g h k).1,fun g h k ↦ ?_⟩
  have t := l' g h k
  rw [(hz g h k).1] at t
  have a := (phase_local _ (z g h k)).inv.mul (show LocalEven _ _ from t)
  rw [inv_mul_cancel_left] at a
  exact a

end Onsiteability.Passage
