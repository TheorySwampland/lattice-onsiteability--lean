import Onsiteability.Cochain

/-!
# Blocking away the two weak terms of a scalar descent

The input is a density and the two steps of the spatial descent, with a
closed degree-three lift. The output is one primitive after a fixed square
blocking and one spatial divergence. The module-level contractions required
in this calculation are constructed on local label functions separately.
-/

noncomputable section
namespace Onsiteability.Density

variable {G M : Type} [Group G] [AddCommGroup M] (ρ : G → End M) (X Y : End M)

/-- A coefficient fixed by both translations and by the group. -/
def Fixed (v : M) : Prop := X v = v ∧ Y v = v ∧ ∀ g, ρ g v = v

/-- Spatial boundary of two edge terms. -/
def div (x y : M) : M := (X-1) x + (Y-1) y

/-- Sum a density over a square of n by n cells. -/
def square (n : ℕ) : End M := sweep X n * sweep Y n

theorem square_comm {X Y Z : End M} (hx : Commute Z X) (hy : Commute Z Y) (n : ℕ) :
    Commute Z (square X Y n) := (sweep_comm hx n).mul_right (sweep_comm hy n)

theorem block_div {X Y : End M} (h : Commute X Y) (n : ℕ) (a b : M) :
    square X Y n (div X Y a b) =
      div (X^n) (Y^n) (sweep Y n a) (sweep X n b) := by
  have hx := (sweep_comm h n).sub_left (Commute.one_left _)
  have hy := (sweep_comm (h.symm.pow_left n) n).sub_left (Commute.one_left _)
  rw [div, map_add, square, end_mul, end_mul, commute_at hx.symm,
    ← end_mul (sweep X n) (X-1), sweep_diff, ← end_mul (sweep Y n) (Y-1),
    sweep_diff, commute_at hy.symm, div]

theorem div_cycle {X Y : End M} (h : Commute X Y) (a b z : M) :
    div X Y (a + (Y-1) z) (b - (X-1) z) = div X Y a b := by
  have he := (h.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  rw [div, div, map_add, map_sub, commute_at he]
  abel

theorem d₁_div {X Y : End M} (hx : ∀ g, Commute (ρ g) X)
    (hy : ∀ g, Commute (ρ g) Y) (a b : G → M) (g h : G) :
    d₁ ρ (fun i ↦ div X Y (a i) (b i)) g h = div X Y (d₁ ρ a g h) (d₁ ρ b g h) := by
  have hu := (hx h).sub_right (Commute.one_right _)
  have hv := (hy h).sub_right (Commute.one_right _)
  simp only [d₁, div, map_add, map_sub, commute_at hu, commute_at hv]
  abel

variable [Fintype G]

theorem block_weak (hr : ∀ g h, ρ (g*h) = ρ h * ρ g)
    (h₂ : ∀ a, (∀ g h k, d₂ ρ a g h k = 0) → ∃ u, ∀ g h, d₁ ρ u g h = a g h)
    (hx : ∀ g, Commute (ρ g) X) (a : G → G → M)
    (hw : ∀ g h k, Fixed ρ X Y (d₂ ρ a g h k)) :
    ∃ u : G → M, ∀ g h, (Y^Fintype.card G-1) (sweep X (Fintype.card G) (a g h)) =
      (Y^Fintype.card G-1) (d₁ ρ u g h) := by
  let w := d₂ ρ a
  let N := Fintype.card G
  let v := weakPrimitive w
  have hv (g h k) : d₂ ρ v g h k = N • w g h k :=
    weakPrimitive_spec ρ (d₃_d₂ ρ hr a) (fun t i j l ↦ (hw i j l).2.2 t) g h k
  have hc (g h k) :
      d₂ ρ (fun i j ↦ sweep X N (a i j) - v i j) g h k = 0 := by
    rw [d₂_sub, d₂_end ρ (fun t ↦ sweep_comm (hx t) N), hv,
      sweep_fixed (hw g h k).1, sub_self]
  obtain ⟨u,hu⟩ := h₂ _ hc
  refine ⟨u,fun g h ↦ ?_⟩
  have hy : Y (v g h) = v g h :=
    weakPrimitive_fixed (fun i j k ↦ (hw i j k).2.1) g h
  have hyp (n : ℕ) : (Y^n) (v g h) = v g h := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, end_mul, hy, ih]
  rw [hu, map_sub, end_sub (Y^_) 1 (v g h), hyp, end_id, sub_self, sub_zero]

/-- Eliminate the weak terms and find a primitive in the actual coefficient module.
The three hypotheses h₁, h₂, h₃ are ordinary cochain exactness of that module. -/
theorem descend (hr : ∀ g h, ρ (g*h) = ρ h * ρ g)
    (h₁ : ∀ d, (∀ g h, d₁ ρ d g h = 0) → ∃ f, ∀ g, d₀ ρ f g = d g)
    (h₂ : ∀ a, (∀ g h k, d₂ ρ a g h k = 0) → ∃ u, ∀ g h, d₁ ρ u g h = a g h)
    (h₃ : ∀ b, (∀ g h k l, d₃ ρ b g h k l = 0) → ∃ β, ∀ g h k, d₂ ρ β g h k = b g h k)
    (hx : ∀ g, Commute (ρ g) X) (hy : ∀ g, Commute (ρ g) Y) (hxy : Commute X Y)
    (d : G → M) (a b : G → G → M) (c : G → G → G → M)
    (hd : ∀ g h, d₁ ρ d g h = div X Y (a g h) (b g h))
    (ha : ∀ g h k, Fixed ρ Y X (d₂ ρ a g h k + (Y-1) (c g h k)))
    (hb : ∀ g h k, Fixed ρ X Y (d₂ ρ b g h k - (X-1) (c g h k)))
    (hc : ∀ g h k l, d₃ ρ c g h k l = 0) :
    let N := Fintype.card G
    ∃ (f : M) (u v : G → M), ∀ g,
      square X Y N (d g) = d₀ ρ f g + div (X^N) (Y^N) (u g) (v g) := by
  let N := Fintype.card G
  obtain ⟨β,hβ⟩ := h₃ c hc
  let p := fun g h ↦ a g h + (Y-1) (β g h)
  let q := fun g h ↦ b g h - (X-1) (β g h)
  have hp (g h k) : Fixed ρ Y X (d₂ ρ p g h k) := by
    unfold p
    rw [d₂_add, d₂_end ρ (fun i ↦ (hy i).sub_right (Commute.one_right _)), hβ]
    exact ha g h k
  have hq (g h k) : Fixed ρ X Y (d₂ ρ q g h k) := by
    unfold q
    rw [d₂_sub, d₂_end ρ (fun i ↦ (hx i).sub_right (Commute.one_right _)), hβ]
    exact hb g h k
  obtain ⟨u,hu⟩ := block_weak ρ Y X hr h₂ hy p hp
  obtain ⟨v,hv⟩ := block_weak ρ X Y hr h₂ hx q hq
  let f₀ := fun g ↦ square X Y N (d g) - div (X^N) (Y^N) (u g) (v g)
  have hf₀ (g h) : d₁ ρ f₀ g h = 0 := by
    have he : d₁ ρ d g h = div X Y (p g h) (q g h) :=
      (hd g h).trans (div_cycle hxy _ _ _).symm
    unfold f₀
    rw [d₁_sub, d₁_end ρ (fun i ↦ square_comm (hx i) (hy i) N), he,
      block_div hxy, d₁_div ρ (fun i ↦ (hx i).pow_right N) (fun i ↦ (hy i).pow_right N),
      div, div, hu, hv, sub_self]
  obtain ⟨f,hf⟩ := h₁ f₀ hf₀
  exact ⟨f,u,v,fun g ↦ by rw [hf]; unfold f₀; rw [sub_add_cancel]⟩

end Onsiteability.Density
