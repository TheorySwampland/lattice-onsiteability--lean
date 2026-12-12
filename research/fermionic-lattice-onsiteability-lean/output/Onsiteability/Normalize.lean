import Onsiteability.Divergence
import Onsiteability.Strong

/-!
# Obtaining all scalar lifts from exact periodic phase laws

Only the scalar on each volume may change. We remove its possible projective
part using consecutive square sizes. The two-lift construction and comparison
then take place in finite-coordinate functions. No vanishing of the strong
class is asserted here.
-/

noncomputable section
namespace Onsiteability.Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L]

/-- Input-label form of the exact group law, allowing a volume scalar. -/
def Laws (d : G → Rule L A) : Prop :=
  ∃ M, ∀ n : ℕ, M ≤ n → ∃ z : G → A, ∀ x, Periodic n x → ∀ g h,
    d₁ trivial z g h + total n x (d₁ pull d g h) = 0

/-- Change a phase convention by a label-independent one-cochain. -/
def recenter (d : G → Rule L A) (a : G → A) (g : G) : Rule L A := d g - const L (a g)

theorem d₁_recenter (d : G → Rule L A) (a : G → A) (g h : G) :
    d₁ pull (recenter d a) g h = d₁ pull d g h - const L (d₁ trivial a g h) := by
  unfold recenter
  rw [d₁_sub]
  simp only [d₁,trivial,end_id,map_add,map_sub,pull_const]

theorem evaluate_div (o : L) (u v : Rule L A) :
    evaluate (fun _ ↦ o) (div (move ex) (move ey) u v) = 0 := by
  have he (p : Point) : translate p (fun _ ↦ o) = fun _ ↦ o := rfl
  simp only [div,end_sub,end_id,map_add,map_sub,evaluate_move,he,sub_self,add_zero]

variable (o : L) {d : G → Rule L A}

theorem Laws.flat (h : Laws d) (g j : G) : Flat (d₁ pull d g j) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun n hn x y hx hy ↦ ?_⟩
  obtain ⟨z,hz⟩ := hM n hn
  exact add_left_cancel ((hz x hx g j).trans (hz y hy g j).symm)

/-- The constant two-cochain has an explicit primitive over *any*
abelian coefficient group. -/
theorem Laws.constant_primitive (h : Laws d) :
    ∃ a : G → A, ∀ g j, d₁ trivial a g j = evaluate (fun _ ↦ o) (d₁ pull d g j) := by
  obtain ⟨M,hM⟩ := h
  have he (n : ℕ) (hn : M ≤ n) :
      ∃ z : G → A, ∀ g j,
        d₁ trivial z g j = -(n^2 • evaluate (fun _ ↦ o) (d₁ pull d g j)) := by
    obtain ⟨z,hz⟩ := hM n hn
    refine ⟨z,fun g j ↦ eq_neg_of_add_eq_zero_left ?_⟩
    rw [← total_background]
    exact hz _ ⟨rfl,rfl⟩ g j
  obtain ⟨v,hv⟩ := he M le_rfl
  obtain ⟨w,hw⟩ := he (M+1) (Nat.le_succ M)
  have line (c : ℤ) (f : G → A) (g j : G) :
      d₁ trivial (fun i ↦ c • f i) g j = c • d₁ trivial f g j := by
    simp only [d₁,trivial,end_id,smul_add,smul_sub]
  refine ⟨fun i ↦ (2*(M:ℤ)-1) • w i - (2*(M:ℤ)+3) • v i,fun g j ↦ ?_⟩
  rw [d₁_sub,line,line,hv,hw,smul_neg,smul_neg,neg_sub_neg,consecutive]

include o in
theorem Laws.lifts (h : Laws d) :
    ∃ (z : G → A) (a b : G → G → Rule L A) (c : G → G → G → Rule L A),
      Lifts (recenter d z) a b c := by
  obtain ⟨z,hz⟩ := h.constant_primitive o
  choose a b he using fun g j ↦ (flat_iff o _).mp (h.flat g j)
  have hh (g j) : d₁ pull (recenter d z) g j = div (move ex) (move ey) (a g j) (b g j) := by
    rw [d₁_recenter,hz]
    exact sub_eq_iff_eq_add.mpr ((he g j).trans (add_comm _ _))
  obtain ⟨c,hc⟩ := lift_exists o hh
  exact ⟨z,a,b,c,hc⟩

/-- The strong test for this density with an allowed constant correction. -/
def StrongTrivial (d : G → Rule L A) : Prop :=
  ∃ (z : G → A) (a b : G → G → Rule L A) (c : G → G → G → Rule L A),
    Lifts (recenter d z) a b c ∧ StrongZero c

include o in
/-- The constant correction makes no new choice in the strong class. -/
theorem Lifts.correction {z w : G → A} {a b a' b' : G → G → Rule L A}
    {c c' : G → G → G → Rule L A}
    (h : Lifts (recenter d z) a b c) (h' : Lifts (recenter d w) a' b' c') :
    Lifts (recenter d z) a' b' c' := by
  refine ⟨fun g i ↦ ?_, h'.2⟩
  have he (v : G → A) {u t : Rule L A}
      (hv : d₁ pull (recenter d v) g i = div (move ex) (move ey) u t) :
      d₁ trivial v g i = evaluate (fun _ ↦ o) (d₁ pull d g i) := by
    have h0 := congrArg (evaluate (fun _ ↦ o)) hv
    rw [d₁_recenter, map_sub, evaluate_const, evaluate_div] at h0
    exact (sub_eq_zero.mp h0).symm
  rw [← h'.1, d₁_recenter, d₁_recenter, he z (h.1 g i), he w (h'.1 g i)]

include o in
theorem Lifts.strongTrivial_iff {z : G → A} {a b : G → G → Rule L A}
    {c : G → G → G → Rule L A} (h : Lifts (recenter d z) a b c) :
    StrongTrivial d ↔ StrongZero c := by
  constructor
  · rintro ⟨w,a',b',c',hw,hz⟩
    exact (h.strongZero_congr o (h.correction o hw)).mpr hz
  · exact fun hz ↦ ⟨z,a,b,c,h,hz⟩

end Onsiteability.Density
