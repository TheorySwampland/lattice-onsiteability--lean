import Onsiteability.Product
import Onsiteability.Endpoint

/-!
# Padding a restriction without changing its effective defect

The parity factor of a fresh graded slot must appear in the denominator of
the defect. We extend the lifts by a genuine action on precisely the missing
slot and use its value at p. This keeps all interval formulae literally
unchanged. This module concerns operator equalities, leaving the geometry,
finite trace comparison and the index-to-circuit step separate.
-/

noncomputable section
namespace Onsiteability

variable {G B A : Type} [Group G] [Group B] [Group A]
  {e : Extension G B} (s : Section e)

theorem interchange {b c : A} (h : Commute b c) (a d : A) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, ← mul_assoc b, h.eq, mul_assoc, mul_assoc]

/-- Add a genuine complementary representation to section lifts. -/
def padLift (D : B → A) (V : G →* A) (g : B) : A := D g * V (lift s g)

theorem parityPower_pair (P : A) (V : G →* A) (t : Bit) :
    parityPower (P * V (parity e)) t = parityPower P t * V (e.inl t) := by
  rw [← parityPower_map]
  rcases bit_cases t with rfl | rfl <;> simp

theorem defect_pad (P : A) (D : B → A) (V : G →* A)
    (hv : ∀ g h, Commute (V g) (D h)) (g h : B) :
    defect s (P * V (parity e)) (padLift s D V) g h = defect s P D g h := by
  simp only [defect, padLift, parityPower_pair]
  rw [interchange (hv _ _), interchange (hv (e.inl _) _), ← map_mul V,
    ← map_mul V, ← lift_mul]
  group

theorem defect_pad_disjoint {R S : Region} (hd : Disjoint R S)
    {D : B → U} (hu : ∀ b, LocalEven R (D b)) {V : G →* U} (hv : Onsite e S V)
    (g h : B) :
    defect s (regionParity (R ⊔ S)) (padLift s D V) g h =
      defect s (regionParity R) D g h := by
  rw [regionParity_sup hd, ← hv.2]
  exact defect_pad s _ _ _ (fun a b ↦
    (hv.1 a).commute (hu b) (Prod.disjoint_iff.mp hd.symm)) _ _

/-- With a common grading, relative boundary lifts act on the defect by
the nonabelian coboundary formula. -/
theorem defect_change (P : A) (D C : B → A) (hp : ∀ g, Commute P (C g)) (g h : B) :
    defect s P (fun b ↦ C b * D b) g h =
      C g * act (D g) (C h) * defect s P D g h * (C (g*h))⁻¹ := by
  have hc (t : Bit) : Commute (parityPower P t) (C (g*h)) := by
    rcases bit_cases t with rfl | rfl
    · rw [parityPower_one]
      exact Commute.one_left _
    · rw [parityPower_odd]
      exact hp _
  rw [defect, ← mul_assoc (parityPower _ _), (hc _).eq, mul_assoc (C (g*h))]
  unfold defect act
  group

variable (D : B → A) (V : G →* A)

theorem act_ignore {v X : A} (h : Commute v X) (u : A) : act (u*v) X = act u X := by
  have he : act v X = X := by rw [act, h.eq, mul_inv_cancel_right]
  rw [← act_act, he]

theorem pad_two_act (hd : ∀ a b, Commute (V a) (D b))
    {X : A} (hx : ∀ a, Commute (V a) X) (g h : B) :
    act (padLift s D V g * padLift s D V h) X = act (D g * D h) X := by
  rw [padLift, padLift, interchange (hd _ _), act_ignore ((hx _).mul_left (hx _))]

variable (O L : B → B → A) (Γ : B → B → B → A)

theorem gamma_pad (ho : ∀ a g h, Commute (V a) (O g h)) (g h k : B) :
    gamma (padLift s D V) O g h k = gamma D O g h k := by
  rw [gamma, padLift, act_ignore (ho _ _ _)]
  rfl

theorem delta_pad (hd : ∀ a b, Commute (V a) (D b))
    (hl : ∀ a g h, Commute (V a) (L g h)) (g h k l : B) :
    delta (padLift s D V) O L g h k l = delta D O L g h k l := by
  rw [delta, pad_two_act s D V hd (fun a ↦ hl a _ _), padLift,
    ← mul_assoc (O g h), act_ignore (hl _ _ _)]
  rfl

theorem nu_pad (hd : ∀ a b, Commute (V a) (D b))
    (ho : ∀ a g h, Commute (V a) (O g h)) (hl : ∀ a g h, Commute (V a) (L g h))
    (hΓ : ∀ a g h k, Commute (V a) (Γ g h k)) (g h k l : B) :
    nu (padLift s D V) O L Γ g h k l = nu D O L Γ g h k l := by
  rw [nu, denominator, delta_pad s D V O L hd hl, pad_two_act s D V hd (fun a ↦ ho a _ _),
    numerator, padLift, act_ignore (ho _ _ _), act_ignore (hΓ _ _ _ _)]
  rfl

/-- All the operator tests on the same chosen interval survive the padding.
Both the prescribed left discrepancy and the total one are included. -/
theorem interval_pad {R S : Region} (hd : Disjoint R S)
    {D : B → U} {O L : B → B → U} {Γ : B → B → B → U} {V : G →* U}
    (hv : Onsite e S V) (hu : ∀ g, LocalEven R (D g))
    (ho : ∀ g h, LocalEven R (O g h)) (hl : ∀ g h, LocalEven R (L g h))
    (hΓ : ∀ g h k, LocalEven R (Γ g h k)) :
    gamma (padLift s D V) O = gamma D O ∧
    delta (padLift s D V) O L = delta D O L ∧
    delta (padLift s D V) O O = delta D O O ∧
    nu (padLift s D V) O L Γ = nu D O L Γ := by
  have hc (a : G) {u : U} (h : LocalEven R u) :=
    (hv.1 a).commute h (Prod.disjoint_iff.mp hd.symm)
  have h1 := fun a g ↦ hc a (hu g)
  have h2 := fun a g h ↦ hc a (ho g h)
  have h3 := fun a g h ↦ hc a (hl g h)
  refine ⟨?_,?_,?_,?_⟩
  · funext g h k
    exact gamma_pad s D V O h2 g h k
  · funext g h k l
    exact delta_pad s D V O L h1 h3 g h k l
  · funext g h k l
    exact delta_pad s D V O O h1 h2 g h k l
  · funext g h k l
    exact nu_pad s D V O L Γ h1 h2 h3 (fun a i j z ↦ hc a (hΓ i j z)) g h k l

end Onsiteability
