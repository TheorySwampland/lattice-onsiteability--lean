import Onsiteability.Degree

/-!
# Local divergence primitive for a removable degree class

The strong degree condition gives the vertex degree as the group difference
of a *spatial divergence* after blocking. Its two local edge functions are
the pointwise controls required for the Majorana pairs.
-/

noncomputable section
namespace Onsiteability.Density.Degree

open Finset
variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L] [Fintype G]

section Weak
variable {M : Type} [AddCommGroup M] (ρ : G → End M) (X Y : End M)

/-- Degree-two analogue of the weak-term correction. -/
def average (w : G → G → M) (g : G) : M := ∑ t, w g t

theorem average_spec {w : G → G → M}
    (hw : ∀ g h k, d₂ ρ w g h k = 0)
    (hf : ∀ t g h, ρ t (w g h) = w g h) (g h : G) :
    d₁ ρ (average w) g h = Fintype.card G • w g h := by
  have he (t : G) : w h t - w (g*h) t + w g (h*t) = w g h := by
    have hh := hw g h t
    rw [d₂,hf] at hh
    exact sub_eq_zero.mp hh
  have hs := sum_congr (s₁ := (univ : Finset G)) rfl (fun t _ ↦ he t)
  have hr : ∑ t, w g (h*t) = ∑ t, w g t := Equiv.sum_comp (Equiv.mulLeft h) (w g)
  rw [sum_add_distrib,sum_sub_distrib,hr,sum_const,card_univ] at hs
  simp only [d₁,average,map_sum,hf]
  exact hs

theorem block (hr : ∀ g h, ρ (g*h) = ρ h * ρ g)
    (h₁ : ∀ d, (∀ g h, d₁ ρ d g h = 0) → ∃ f, ∀ g, d₀ ρ f g = d g)
    (hx : ∀ g, Commute (ρ g) X) (a : G → M)
    (hw : ∀ g h, Fixed ρ X Y (d₁ ρ a g h)) :
    ∃ u : M, ∀ g, (Y^Fintype.card G-1) (sweep X (Fintype.card G) (a g)) =
      (Y^Fintype.card G-1) (d₀ ρ u g) := by
  let w := d₁ ρ a
  let N := Fintype.card G
  let v := average w
  have hv (g h) : d₁ ρ v g h = N • w g h :=
    average_spec ρ (d₂_d₁ ρ hr a) (fun t i j ↦ (hw i j).2.2 t) g h
  have hc (g h) : d₁ ρ (fun i ↦ sweep X N (a i) - v i) g h = 0 := by
    rw [d₁_sub,d₁_end ρ (fun t ↦ sweep_comm (hx t) N),hv,sweep_fixed (hw g h).1,sub_self]
  obtain ⟨u,hu⟩ := h₁ _ hc
  refine ⟨u,fun g ↦ ?_⟩
  have hy : Y (v g) = v g := by
    unfold v average
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hw g i).2.1
  have hyp (n : ℕ) : (Y^n) (v g) = v g := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,end_mul,hy,ih]
  rw [hu,map_sub,end_sub (Y^_) 1 (v g),hyp,end_id,sub_self,sub_zero]

end Weak

variable (q : L → G)
  {d a b : G → Rule L A} {c : G → G → Rule L A}

/-- Fixing the same lift, a trivial strong class gives two edge functions
whose divergence removes the vertex degrees. -/
theorem primitive (hd : Lifts d a b c) (hz : StrongZero c)
    (hq : ∀ g a, q (g • a) = g*q a) :
    let N := Fintype.card G
    ∃ u v : Rule L A, ∀ g, square (move ex) (move ey) N (d g) =
      d₀ pull (div (move ex ^ N) (move ey ^ N) u v) g := by
  let N := Fintype.card G
  obtain ⟨t,ht⟩ := hz
  let c' := fun i j ↦ c i j - const L (t i j)
  have hc (i j k) : d₂ pull c' i j k = 0 := by
    unfold c'
    rw [d₂_sub,ht,sub_self]
  obtain ⟨β,hβ⟩ := exact₂ q hq c' hc
  let p := fun g ↦ a g + dy (β g)
  let r := fun g ↦ b g - dx (β g)
  have hp (g h) : Fixed (pull (G := G)) (move ey) (move ex) (d₁ pull p g h) := by
    obtain ⟨s,_,hs,_⟩ := hd.2 g h
    unfold p
    rw [d₁_add,d₁_end pull pull_dy,hβ]
    unfold c'
    rw [map_sub,dy_const,sub_zero,hs]
    exact ⟨rfl,rfl,fun _ ↦ rfl⟩
  have hr (g h) : Fixed (pull (G := G)) (move ex) (move ey) (d₁ pull r g h) := by
    obtain ⟨_,s,_,hs⟩ := hd.2 g h
    unfold r
    rw [d₁_sub,d₁_end pull pull_dx,hβ]
    unfold c'
    rw [map_sub,dx_const,sub_zero,hs]
    exact ⟨rfl,rfl,fun _ ↦ rfl⟩
  obtain ⟨u,hu⟩ := block pull (move ey) (move ex) mul_pull (exact₁ q hq)
    (fun g ↦ pull_comm g ey) p hp
  obtain ⟨v,hv⟩ := block pull (move ex) (move ey) mul_pull (exact₁ q hq)
    (fun g ↦ pull_comm g ex) r hr
  refine ⟨u,v,fun g ↦ ?_⟩
  have he : d g = div (move ex) (move ey) (p g) (r g) :=
    (hd.1 g).trans (div_cycle (move_comm ex ey) _ _ (β g)).symm
  have h₁ := ((pull_comm (A:=A) (L:=L) g ex).pow_right N).sub_right (Commute.one_right _)
  have h₂ := ((pull_comm (A:=A) (L:=L) g ey).pow_right N).sub_right (Commute.one_right _)
  rw [he,block_div (move_comm ex ey),div,hu,hv,d₀,d₀,d₀,div,
    map_add,commute_at h₁,commute_at h₂,map_sub,map_sub]
  abel

end Onsiteability.Density.Degree
