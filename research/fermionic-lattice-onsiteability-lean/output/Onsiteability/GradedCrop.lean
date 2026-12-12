import Onsiteability.RelativeBoundary

/-! # Keep the prescribed edge mask and crop the neutral program on a larger set -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette
open Onsiteability.Texture (Square Edge Edges rep reduce)
open scoped Classical
variable {B : Type} [Group B] [Fintype B]
  {N n d D b r j m a : ℕ} [NeZero N] [NeZero d] {c : Cell}
  {net aux : Site → Region} {K : Square N → Region} {f : Square N → Address}
  {P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B)}
variable {p : PhysicalPanel P K net a f} {u t : B → Bits B} {c₀ : B → B → Bits B}
  {v : 0 < 2*n*(d*N)} {l : ℕ} {M : Mask}
variable {Z : B → U} {U₀ : B → U} {e₀ : B → Bits B}
variable {D₀ : Disk} {q τ ζ ρ k : ℕ} {A S : Finset Site} {V : U} {g : B}
  {y : Square N → Site}

def wordCost (n a d : ℕ) := layers (gradeWidth n a d)
def balanceReach (n a d s : ℕ) := s + wordCost n a d * wordCost n a d
def diskCost (n a d s : ℕ) := neutralCost (balanceReach n a d s) (2*n*d) + wordCost n a d

namespace Wired
variable (h : Wired p) (rad : GradeRange a u t c₀)
include h rad

omit [NeZero d] in
theorem residual_program
    (ch : BlockChart K net (2*n*(d*N)) (2*n*d) y)
    (col : 2*(2*n*d)+1 ∣ 2*n*(d*N)) (per : 2*balanceReach n a d k+1 ∣ 2*n*(d*N))
    (mov : Mobile net (torus (2*n*(d*N))) (2*n*(d*N)) k V)
    (degree : Profile P K V (fullBits n d N v u t g)) :
    NeutralOn P K net (torus (2*n*(d*N))) (2*n*(d*N))
      (neutralCost (balanceReach n a d k) (2*n*d)) (V * (value (p.program (fill v u t g)))⁻¹) := by
  obtain ⟨z⟩ := h.2
  have q := (p.valid (h.whole_read (v := v) rad g)).mobile z.geo.separated
  exact (full_remainder p g degree).entire z ch v col per (mov.mul q.inv)

omit [NeZero d] in
theorem crop (big : 2*(l+1+1) < N)
    (fit : FitsDisk D₀ (2*n*(d*N)) ρ) (size : diskCost n a d k ≤ ρ)
    (qi : τ ≤ 2*ρ) (sub : D₀.core τ ⊆ A) (in₀ : A ⊆ D₀.sites 0)
    (cover : ∀ i : Edge (Square N), p.supp i ⊆ D₀.core τ → coord i.2 ∈ cells l)
    (inside : p.Fits A (partialFill v l u t g))
    (neutral : NeutralOn P K net (torus (2*n*(d*N))) (2*n*(d*N))
      (neutralCost (balanceReach n a d k) (2*n*d)) (V * (value (p.program (fill v u t g)))⁻¹)) :
    ∃ Y, Implemented net A (2*n*(d*N)) (diskCost n a d k) Y ∧
      Profile P K Y (zoneBits v l u t g) ∧ Cut.AgreesOn Y V ((D₀.core (margin ρ)).sup net) := by
  obtain ⟨z⟩ := h.2
  obtain ⟨B₀,b₀,n₀,r₀⟩ := neutral
  let full := p.program (fill v u t g)
  let part := p.program (partialFill v l u t g)
  have vc := b₀.chain (p.valid (h.disk_read (v := v) (l := l) rad g))
  have vf := b₀.chain (p.valid (h.whole_read (v := v) rad g))
  have e : value (B₀ ++ full) = V := by
    rw [value_append,r₀,inv_mul_cancel_right]
  have w := cutoff_valid vc A
  refine ⟨_,⟨_,w,rfl⟩,?_,?_⟩
  · rw [cutoff_append,value_append,p.supported inside]
    have q := ((n₀.cut A).product p.split).mul (disk_profile (v := v) (u := u) (t := t) p big g)
    rwa [zero_add (zoneBits v l u t g)] at q
  have b : cutoff (D₀.core τ) part = cutoff (D₀.core τ) full := by
    refine p.cut_eq fun i hi x ↦ ?_
    exact disk_full _ (smul_periodic (field_period v rfl x) _) _ _ i (cover i hi)
  have j : cutoff (D₀.core τ) (cutoff A (B₀ ++ part)) = cutoff (D₀.core τ) (B₀ ++ full) := by
    rw [cutoff_nested sub,cutoff_append,cutoff_append,b]
  rw [← e]
  exact shared_core fit z.geo.separated (w.enlarge (Finset.coe_subset.mpr (in₀.trans fit.subset)))
    vf size qi j

end Wired

end Onsiteability.Face
