import Onsiteability.ComparisonFlow

/-! # Index of a change of lifts, given the localized conjugators -/

noncomputable section
namespace Onsiteability.Cut

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {D : Disk} {d : Cut} {c : Cell} {m R : ℕ}

theorem relative_index (s : Section e) (hd : D.Large R) (hR : m+16*(m*m) ≤ R)
    (U₀ X T : B → U)
    (hx : ∀ g, LocalEven ((d.belt D R).sup (d.net D R c)) (X g) ∧
      Bidirectional (d.net D R c) d.inside (3*(m*m)) (X g))
    (ht : ∀ g, LocalEven ((d.belt D R).sup (d.net D R c)) (T g) ∧
      Bidirectional (d.net D R c) d.inside (3*(m*m)) (T g))
    (agree : ∀ g h, act (T g) (X h) = act (U₀ g) (X h))
    (hf : ∀ g h, Implemented (d.net D R c) (d.belt D R) 0 R
      (defect s (d.P D R c) U₀ g h))
    (hg : ∀ g h, Implemented (d.net D R c) (d.belt D R) 0 R
      (defect s (d.P D R c) (fun k ↦ X k * U₀ k) g h)) (g : B) :
    d.IndexOne D R c (X g) := by
  let n := d.circle c hd
  let w := buffer R/10
  let f := defect s (d.P D R c) U₀
  let f' := defect s (d.P D R c) (fun k ↦ X k * U₀ k)
  have p : 40*w ≤ n.period := by
    change 40*(buffer R/10) ≤ D.circumference
    linarith [hd.long,buffer_pos R]
  have pos : 0 ≤ w := div_nonneg (buffer_pos R).le (by norm_num)
  have rx (k : B) := comparison_range hd hR (hx k).1 (hx k).2
  have rt (k : B) := comparison_range hd hR (ht k).1 (ht k).2
  have law {v : U} (h : Implemented (d.net D R c) (d.belt D R) 0 R v) :
      n.Range v w ∧ ∀ t, n.flow v w t = 1 := by
    obtain ⟨C,hc,rfl⟩ := h
    exact circuit_flow hd hc
  have par (b : B) : Commute (d.P D R c) (X b) := (hx b).2.localEven.commutes_parity
  have eq (a b : B) : X a * act (T a) (X b) * f a b = f' a b * X (a*b) := by
    unfold f' f
    rw [agree,defect_change s _ U₀ X par,inv_mul_cancel_right]
  exact index_of_flow hd (hx g).1 (rx g) (fun t ↦ CircleNet.flow_character pos p rx rt
    (fun a b ↦ (law (hf a b)).1) (fun a b ↦ (law (hg a b)).1) t
    (fun a b ↦ (law (hf a b)).2 t) (fun a b ↦ (law (hg a b)).2 t) eq g)

end Onsiteability.Cut
