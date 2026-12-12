import Onsiteability.Product
import Onsiteability.Phase
import Onsiteability.Grading

/-!
# Exact scalar correction

Original proof, finite-volume-route.md, "Scalar correction".
Starting with the same honest target representations on the same blocks,
a pointwise scalar discrepancy defines a character trivial on parity. One
chosen target block absorbs it at no cost in depth or ancillary dimension.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

theorem character_of_phase {A V : G →* U} {p : G} (hp : A p = V p)
    (h : ∀ g, ∃ z : Phase, A g = phase z * V g) :
    ∃ χ : G →* Phase, χ p = 1 ∧ ∀ g, A g = phase (χ g) * V g := by
  choose f hf using h
  have trivial (g) (hg : A g = V g) : f g = 1 := by
    apply phase_injective
    apply mul_right_cancel (b := V g)
    rw [← hf, hg, map_one, one_mul]
  have h1 : f 1 = 1 := trivial _ (by simp)
  have hm (g k : G) : f (g*k) = f g * f k := by
    apply phase_injective
    apply mul_right_cancel (b := V (g*k))
    rw [← hf, map_mul A, hf g, hf k, phase_pair phase phase_central, map_mul V]
  exact ⟨⟨⟨f,h1⟩,hm⟩, trivial p hp, hf⟩

/-- Change an onsite representation by a one-dimensional character. -/
def twist (χ : G →* Phase) (v : G →* U) : G →* U :=
  pairRep (phase.comp χ) v (fun g k ↦ phase_central (χ g) (v k))

theorem twist_onsite {R : Region} {v : G →* U} (hv : Onsite e R v)
    {χ : G →* Phase} (hp : χ (parity e) = 1) : Onsite e R (twist χ v) := by
  refine ⟨fun g ↦ (phase_local R _).mul (hv.1 g), ?_⟩
  change phase (χ (parity e)) * v (parity e) = regionParity R
  rw [hp, map_one, one_mul, hv.2]

/-- Only the target at one named site is changed. -/
def twistAt (x : Site) (χ : G →* Phase) (u : Site → G →* U) (y : Site) : G →* U :=
  if y = x then twist χ (u y) else u y

theorem product_twistAt (x : Site) (χ : G →* Phase) (u : Site → G →* U) (g : G)
    (l : List Site) (hn : l.Nodup) :
    onsiteProduct l (twistAt x χ u) g =
      if x ∈ l then phase (χ g) * onsiteProduct l u g else onsiteProduct l u g := by
  induction l with
  | nil => simp [onsiteProduct]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    change twistAt x χ u a g * onsiteProduct l (twistAt x χ u) g = _
    rw [ih hl]
    by_cases he : a = x
    · subst a
      rw [ite_eq_right ha, ite_eq_left (List.mem_cons_self ..), twistAt, ite_eq_left rfl]
      exact mul_assoc _ _ _
    · rw [twistAt, ite_eq_right he]
      by_cases hx : x ∈ l
      · rw [ite_eq_left hx, ite_eq_left (List.mem_cons_of_mem _ hx), ← mul_assoc,
          (phase_central _ _).symm.eq, mul_assoc]
        rfl
      · rw [ite_eq_right hx, ite_eq_right (by simp [hx, Ne.symm he])]
        rfl

theorem correct_target {L : ℕ} (b : Blocking L) (c : Cell) (x : Site) (hx : x ∈ b.anchor)
    {u : Site → G →* U} (hu : ∀ y ∈ b.anchor, Onsite e (b.enlarged c y) (u y))
    (A V : G →* U) (hv : ∀ g, V g = b.product u g)
    (hp : A (parity e) = V (parity e))
    (h : ∀ g, ∃ z : Phase, A g = phase z * V g) :
    ∃ u' : Site → G →* U, (∀ y ∈ b.anchor, Onsite e (b.enlarged c y) (u' y)) ∧
      ∀ g, A g = b.product u' g := by
  obtain ⟨χ, hχ, hA⟩ := character_of_phase hp h
  refine ⟨twistAt x χ u, ?_, ?_⟩
  · intro y hy
    rw [twistAt]
    split
    · exact twist_onsite (hu y hy) hχ
    · exact hu y hy
  · intro g
    change A g = onsiteProduct b.anchor.toList (twistAt x χ u) g
    rw [product_twistAt x χ u g _ (Finset.nodup_toList _),
      ite_eq_left (Finset.mem_toList.mpr hx), hA, hv]
    rfl

end Onsiteability
