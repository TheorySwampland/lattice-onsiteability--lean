import Onsiteability.Variation

/-! # A comparison with one reference grid gives a single local density -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Interaction
open Onsiteability.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}

def recovered {d N : ℕ} [NeZero N] (o : Grid d → B) (a : ℕ)
    (δ : B → (Grid (d*N) → B) → Phase) (g : B) :=
  Interaction.density o (resetRule o a (reading δ g))

omit [NeZero d] in
theorem recover_at {R N : ℕ} [NeZero R] [NeZero N] {o : Grid d → B}
    {δ : B → (Grid (d*R) → B) → Phase} {δ' : B → (Grid (d*N) → B) → Phase}
    (hR : 2*a < R) (hN : 4*a < N)
    (p : ∀ g x i y, MatchAt a 0 x i y →
      change (reading δ g) o x 0 = change (reading δ' g) o y i) :
    DensityAt d N δ' (recovered o a δ) := by
  refine ⟨fun g ↦ reading δ' g (fun _ ↦ o),fun x hx g ↦ ?_⟩
  have l := (reset_increment o hR (p g)).total (reset_depends o a _) hN (coarse_periodic hx)
  change Additive.ofMul (inputPhase δ' g (board (fun i ↦ coarse d x (rep i)))) = _ at l
  rw [board_coarse] at l
  exact l

def Setup.ResetComparison {R : ℕ} [NeZero R] [NeZero N]
    (H : Setup S q b C (d*R)) (L : Setup S q b C (d*N))
    (V : VertexRule B) (u t : Bits B) (o : Grid d → B) (a : ℕ) : Prop :=
  ∀ (g : B) (x : Square R → Grid d → B) (i : Square N) (y : Square N → Grid d → B),
    MatchAt a 0 x i y →
      Linked H.A L.A s (H.explicitControl V u t) (L.explicitControl V u t) g
        (board x) (board (Function.update x 0 o)) (board y) (board (Function.update y i o))

theorem Setup.Uses.recover_density {R : ℕ} [NeZero R] {H : Setup S q b C (d*R)}
    (h : H.Uses V α) (hq : RegularCopy e q) (size : vertexSize b r j m ≤ n)
    (erase : Erases V d u t) {o : Grid d → B} (hR : 2*a < R)
    (v : ∃ K : ℕ, ∀ (N : ℕ) [NeZero N], K ≤ N →
      ∃ L : Setup S q b C (d*N), L.Uses V α ∧ H.ResetComparison L V u t o a) :
    ∃ δ, ScalarLaw s H.A H.T (H.explicitControl V u t) δ ∧
      DensityTail s S q b C V α u t d (recovered o a δ) := by
  obtain ⟨K,w⟩ := v
  obtain ⟨δ,l,_⟩ := (h.explicit_law hq size erase).2
  refine ⟨δ,l,K+4*a+1,fun N _ hN ↦ ?_⟩
  obtain ⟨L,y,p⟩ := w N (by omega)
  obtain ⟨δ',m,_⟩ := (y.explicit_law hq size erase).2
  exact ⟨L,δ',y,m,recover_at hR (by omega)
    (fun g x i z j ↦ (p g x i z j).change_eq l m)⟩

end Onsiteability.Face
