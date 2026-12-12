import Onsiteability.CoarseReadout

/-! # The group law of a common density on all blocked fields -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {d N : ℕ} [NeZero d] [NeZero N] {δ : B → (Grid (d*N) → B) → Phase}
  {a : B → Density.Rule (Grid d → B) Angle}

def DensityAt (d N : ℕ) (δ : B → (Grid (d*N) → B) → Phase)
    (a : B → Density.Rule (Grid d → B) Angle) : Prop :=
  ∃ z : B → Angle, ∀ x, Periodic (d*N) x → ∀ g,
    Additive.ofMul (inputPhase δ g (onGrid (d*N) x)) =
      z g + total N (coarse d x) (a g)

theorem DensityAt.compatible (h : DensityAt d N δ a)
    (mul : ∀ g k x, inputPhase δ (g*k) x = inputPhase δ k x * inputPhase δ g (k • x)) :
    ∃ z : B → Angle, ∀ x, Periodic N x → ∀ g k,
      d₁ Density.trivial z g k + total N x (d₁ pull a g k) = 0 := by
  obtain ⟨z,l⟩ := h
  refine ⟨z,fun x hx g k ↦ ?_⟩
  obtain ⟨w,m,rfl⟩ := coarse_full hx
  have eq := congrArg Additive.ofMul (mul g k (onGrid (d*N) w))
  rw [ofMul_mul,l _ m,l _ m,← grid_smul,l _ (smul_periodic m k),coarse_smul] at eq
  have y : total N (coarse d w) (pull k (a g)) = total N (k • coarse d w) (a g) := by
    rw [total,commute_at (square_comm (pull_comm k ex) (pull_comm k ey) N).symm,evaluate_pull]
    rfl
  rw [d₁,Density.trivial,end_id,d₁,total_add,total_sub,y]
  calc
    _ = (z k + total N (coarse d w) (a k) + (z g + total N (k • coarse d w) (a g))) -
      (z (g*k) + total N (coarse d w) (a (g*k))) := by abel
    _ = 0 := sub_eq_zero.mpr eq.symm

variable {f : Family G} {M D j r k m n b : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}

def DensityTail (s : Section e) (S : Mesh s f D j r k m pn v R X M)
    (q : Site → G →* U) (b : ℕ) (C : EdgeRule B) (V : VertexRule B) (α : VertexPhase B)
    (u t : Bits B) (d : ℕ) [NeZero d] (a : B → Density.Rule (Grid d → B) Angle) : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) [NeZero N], K ≤ N →
    ∃ (L : Setup S q b C (d*N)) (δ : B → (Grid (d*N) → B) → Phase),
      L.Uses V α ∧ ScalarLaw s L.A L.T (L.explicitControl V u t) δ ∧ DensityAt d N δ a

theorem DensityTail.laws (h : DensityTail s S q b C V α u t d a) : Laws a := by
  obtain ⟨K,v⟩ := h
  refine ⟨K+1,fun N hN ↦ ?_⟩
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨_,_,_,l,h⟩ := v N (by omega)
  exact h.compatible l.input_law

end Onsiteability.Face
