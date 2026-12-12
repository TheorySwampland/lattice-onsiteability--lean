import Onsiteability.PassagePair

/-! # Both pentagon paths under the transported, even endpoint comparison -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {B : Type} [Group B] {p : Passage} {T : B → U} {O P Q L : B → B → U}
  {γ β : B → B → B → U}

theorem change_ratio
    (d : ∀ g, p.Motion 2 (T g)) (o : ∀ g h, p.Motion 7 (O g h))
    (e : ∀ g h k, SeparatedProduct (p.region 14 p.a p.a) (p.region 14 p.b p.b)
      (gamma T O g h k) (γ g h k) (β g h k))
    (l : ∀ g h, p.Local 30 p.a p.a (P g h))
    (v : ∀ a b, p.Local 15 p.mid p.b ((L a b)⁻¹ * O a b))
    (g h k m : B) (z : Commute (ratio T O L γ g h k m) (targetChange O P g h k m)) :
    ratio T (adjusted O P) (adjusted L P) (redefine T O γ P) g h k m =
      ratio T O L γ g h k m := by
  have R (x y z : B) : p.Local 14 p.b p.b (β x y z) := (e x y z).2.1
  have f := (o g h).mul (d (g*h))
  have u := (d g).mul (d h)
  have right_move (x y z : B) {w : U} (hw : p.Local 30 p.a p.a w) :
      p.Local 32 p.a p.a (act (right T O x y z) w) := by
    rw [right,← act_act]
    exact ((d x).conj (o y z)).move (by decide) ((o x (y*z)).move (by decide) hw
      (by decide)) (by decide)
  have rm : p.Local 34 p.a p.a (act (act (T g) (right T O h k m)) (P g (h*(k*m)))) := by
    change p.Local 34 p.a p.a (act (T g * right T O h k m * (T g)⁻¹) _)
    rw [← act_act,← act_act (T g)]
    have y := (d g).inv.move (by decide) (l g (h*(k*m))) (by decide)
    rw [right,← act_act (act (T h) _)]
    exact (d g).move (by decide) (((d h).conj (o k m)).move (by decide)
      ((o h (k*m)).move (by decide) y (by decide)) (by decide)) (by decide)
  have vF := f.move (by decide) (v k m) (by decide)
  have vH := u.move (by decide) (v k m) (by decide)
  refine ratio_change T O L γ P β g h k m (fun a b c ↦ (e a b c).2.2.symm)
    ((R g h k).opposite (right_move g h k (l (g*h*k) m)) (by decide) (by decide))
    (((d g).move (by decide) (R h k m) (by decide)).opposite rm (by decide) (by decide))
    (mul_inv_cancel_left (L k m) (O k m)).symm ?_ ?_ ?_ z
  · exact (((o g h).move (by decide) (l (g*h) (k*m)) (by decide)).before vF
      (by decide) (by decide)).symm
  · exact (((d g).move (by decide) (l h (k*m)) (by decide)).before vH
      (by decide) (by decide)).symm
  · exact ((((d g).conj (o h (k*m))).move (by decide) (l g (h*(k*m))) (by decide)).before vH
      (by decide) (by decide)).symm

theorem remove_ratio
    (d : ∀ g, p.Motion 2 (T g)) (o : ∀ g h, p.Motion 7 (O g h))
    (q : ∀ g h, p.Local 30 p.b p.b (Q g h))
    (v : ∀ g h, p.Local 30 p.a p.mid (L g h))
    (w : ∀ g h k, p.Local 1 p.a p.a (γ g h k)) (P : B → B → U) (g h k m : B) :
    ratio T (adjusted O (fun x y ↦ P x y * Q x y)) L γ g h k m =
      ratio T (adjusted O P) L γ g h k m := by
  refine ratio_remove T O L γ P Q g h k m ?_ ?_ ?_
  · exact ((d g).move (by decide) (q h k) (by decide)).opposite
      (((d g).conj (o h k)).move (by decide) (w g (h*k) m) (by decide)) (by decide) (by decide)
  · exact (q g h).opposite ((o g h).move (by decide) (w (g*h) k m) (by decide))
      (by decide) (by decide)
  · exact (q g h).after (((o g h).mul (d (g*h))).move (by decide)
      (v k m) (by decide)) (by decide) (by decide)

end Onsiteability.Passage
