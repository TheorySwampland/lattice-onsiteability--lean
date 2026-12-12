import Onsiteability.CoreTravel

/-! # The multiplication error of a graded disk is exactly supported away from the core -/

noncomputable section
namespace Onsiteability.Face
open Cut
open scoped Classical
variable {L r j k m q a b : ℕ} {D : Disk} {S A : Finset Site}
  {n : Site → Region} {u v w : U} {C H : Circuit}
variable {B : Type} [Group B] {Z U₀ U₁ : B → U}

def defectReach (q j : ℕ) := q+2*j+2*j

variable (stat : ∀ i, Mobile n (torus L) L 0 (Z i))
  (move : ∀ i, Mobile n (torus L) L j (U₀ i))
  (law : ∀ i l, residueDefect Z U₁ i l = 1)
  (agree : ∀ i, AgreesOn (U₀ i) (U₁ i) ((D.core q).sup n))

include stat move in
theorem relative_spread (g h : B) :
    Mobile n (torus L) L (j+j+j) (residueDefect Z U₀ g h) :=
  ((move g).mul (stationary_act (stat g) (move h))).mul (move _).inv

include stat move law agree in
theorem relative_interior (fit : FitsDisk D L r) (t : j ≤ r) (g h : B) :
    AgreesOn (residueDefect Z U₀ g h) 1 ((D.core (defectReach q j)).sup n) := by
  intro X hx
  let Y := conjugate (U₀ (g*h))⁻¹ X
  have m : Y ∈ localAlg ((D.core (q+2*j)).sup n) :=
    (move _).backward.cores fit t le_rfl _ hx
  have y : Y ∈ localAlg ((D.core q).sup n) :=
    localAlg_mono (Finset.sup_mono (D.core_anti (Nat.le_add_right ..))) m
  have e := cut_stationary (stat g) ((D.core_sub q).trans fit.subset) (agree h)
  have v := (stationary_act (stat g) (move h)).forward.cores fit t (a := q) le_rfl _ m
  have p : U₁ g * act (Z g) (U₁ h) = U₁ (g*h) := mul_inv_eq_one.mp (law g h)
  rw [residueDefect,conjugate_mul,conjugate_mul]
  change conjugate (U₀ g) (conjugate (act (Z g) (U₀ h)) Y) = _
  rw [agree g _ v,e _ y,← conjugate_mul,p,← agree _ _ y]
  unfold Y
  rw [← conjugate_mul,mul_inv_cancel]

include stat move law agree in
theorem relative_belt (fit : FitsDisk D L r) (t : j ≤ r)
    (loc : ∀ g, LocalEven (A.sup n) (U₀ g)) (sub : A ⊆ torus L) (g h : B) :
    LocalEven ((A \ D.core (defectReach q j)).sup n) (residueDefect Z U₀ g h) := by
  have z := ((stat g).keeps sub).act_even (stat g).localEven.2 (loc h)
  apply ((loc g).mul z |>.mul (loc (g*h)).inv).trim (S := (D.core (defectReach q j)).sup n)
  · rw [← Finset.sup_union]
    apply Finset.sup_mono
    exact fun i hi ↦ by
      by_cases a : i ∈ D.core (defectReach q j)
      · exact Finset.mem_union_right _ a
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,a⟩)
  exact fun X hx ↦ (relative_interior stat move law agree fit t g h X hx).trans (conjugate_one X)

end Onsiteability.Face
