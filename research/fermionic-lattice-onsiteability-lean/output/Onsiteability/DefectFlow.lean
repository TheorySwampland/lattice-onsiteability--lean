import Onsiteability.FlowPrimitive
import Onsiteability.ComparisonFlow

/-! # Reading the squared index of the reference defects from a true boundary table -/

noncomputable section
namespace Onsiteability.Cut

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {D : Disk} {d : Cut} {c : Cell} {m R : ℕ}

theorem defect_flow (s : Section e) (hd : D.Large R) (hR : m+16*(m*m) ≤ R)
    (U₀ X T : B → U)
    (hx : ∀ g, LocalEven ((d.belt D R).sup (d.net D R c)) (X g) ∧
      Bidirectional (d.net D R c) d.inside (3*(m*m)) (X g))
    (ht : ∀ g, LocalEven ((d.belt D R).sup (d.net D R c)) (T g) ∧
      Bidirectional (d.net D R c) d.inside (3*(m*m)) (T g))
    (agree : ∀ g h, act (T g) (X h) = act (U₀ g) (X h))
    (hf : ∀ g h, Implemented (d.net D R c) (d.belt D R) 0 R
      (defect s (d.P D R c) U₀ g h)) :
    let n := d.circle c hd
    let w := buffer R / 10
    let Θ := defect s (d.P D R c) (fun g ↦ X g * U₀ g)
    (∀ g, n.Range (X g)⁻¹ w) ∧
    (∀ g h, LocalEven n.whole (Θ g h) ∧ n.Range (Θ g h) (6*w)) ∧
    ∀ g h t, n.flow (X g)⁻¹ w t * n.flow (X h)⁻¹ w t * n.flow (Θ g h) (6*w) t =
      n.flow (X (g*h))⁻¹ w t := by
  let n := d.circle c hd
  let w := buffer R / 10
  let Ω := defect s (d.P D R c) U₀
  let Θ := defect s (d.P D R c) (fun g ↦ X g * U₀ g)
  have p : 48*w ≤ n.period := by
    change 48*(buffer R/10) ≤ D.circumference
    linarith [hd.long,buffer_pos R]
  have pos : 0 ≤ w := div_nonneg (buffer_pos R).le (by norm_num)
  have rx (g : B) := comparison_range hd hR (hx g).1 (hx g).2
  have rt (g : B) := comparison_range hd hR (ht g).1 (ht g).2
  have law (g h : B) : LocalEven n.whole (Ω g h) ∧ n.Range (Ω g h) w ∧
      ∀ t, n.flow (Ω g h) w t = 1 := by
    obtain ⟨C,hc,eq⟩ := hf g h
    change value C = Ω g h at eq
    rw [← eq]
    exact ⟨hc.local_value,circuit_flow hd hc⟩
  have par (g : B) : Commute (d.P D R c) (X g) := (hx g).2.localEven.commutes_parity
  have eq (g h : B) : Θ g h = X g * act (T g) (X h) * Ω g h * (X (g*h))⁻¹ := by
    unfold Θ Ω
    rw [agree,defect_change s _ U₀ X par]
  have q := CircleNet.primitive pos p rx rt (fun g h ↦ (law g h).2.1)
    (fun g h ↦ (law g h).2.2) eq
  refine ⟨fun g ↦ (rx g).inv,fun g h ↦ ⟨?_,(q g h).1⟩,fun g h ↦ (q g h).2⟩
  change LocalEven n.whole (Θ g h)
  rw [eq,act]
  exact (((hx g).1.mul (((ht g).1.mul (hx h).1).mul (ht g).1.inv)).mul
    (law g h).1).mul (hx (g*h)).1.inv

end Onsiteability.Cut
