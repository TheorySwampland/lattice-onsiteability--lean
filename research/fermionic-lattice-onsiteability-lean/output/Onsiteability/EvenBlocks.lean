import Onsiteability.PeriodicLabel

/-! # Actual even block factors after extracting the Majorana word -/

noncomputable section
namespace Onsiteability
open Density.Texture

variable {ι : Type} [Fintype ι] {K : ι → Region} {u : U}

def EvenBlocks (K : ι → Region) (u : U) : Prop :=
  let V := fun i ↦ Piece.unitary (K i) u
  (∀ i, LocalEven (K i) (V i) ∧ Cut.AgreesOn u (V i) (K i)) ∧
    ∃! t : Phase, u = phase t * Parallel.over Finset.univ V

theorem BlockAction.even_blocks (p : BlockAction K u 0)
    (d : ∀ i j, i ≠ j → Disjoint (K i) (K j)) : EvenBlocks K u := by
  have h := Piece.factor (fun i _ j _ ↦ d i j) p.localEven (fun j _ ↦ p.normalizes j)
  refine ⟨fun i ↦ ?_,h.2.2⟩
  obtain ⟨a,b,c⟩ := h.1 i (Finset.mem_univ i)
  have e : Piece.degreeAt (K i) u = 1 := b.unique (p.degree i)
  have l : LocalDegree (K i) (Piece.unitary (K i) u) 1 := by rw [← e]; exact a.1
  dsimp only at c
  rw [e,parityPower_one,mul_one] at c
  exact ⟨l.isEven,c⟩

namespace Face
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d]

def edgeWord (n d : ℕ) [NeZero d] (u v : B → Bits B) (g : B) (z : Grid (d*N) → B) :=
  letI : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  word n d (extendGrid (g⁻¹ • z)) (u g) (v g) (N := N)

namespace Setup.Uses

variable (h : L.Uses V α) {u v : B → Bits B} {c : B → B → Bits B}
    (t : Density.Degree.BlockLift d (inputBits V) u v c)
    (size : vertexSize b r j m ≤ n)
include h t size

theorem extract_word (g : B) (z : Grid (d*N) → B) :
    EvenBlocks (zones f.cell D n b r j m d B (N := N))
      (L.residue g z * (edgeWord n d u v g z)⁻¹) := by
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  have a := h.decompose_degrees t (NeZero.pos d) size (extendGrid_periodic (g⁻¹ • z)) g
  rw [onGrid_extended,smul_inv_smul] at a
  exact a.even_blocks (zone_disjoint pn (NeZero.pos d))

theorem decomposition (g : B) (z : Grid (d*N) → B) :
    let K := zones f.cell D n b r j m d B (N := N)
    let W := edgeWord n d u v g z
    let Y := fun i ↦ Piece.unitary (K i) (L.residue g z * W⁻¹)
    (∀ i, LocalEven (K i) (Y i)) ∧
      ∃! a : Phase, L.residue g z = phase a * Parallel.over Finset.univ Y * W := by
  have e := h.extract_word t size g z
  obtain ⟨a,p,z'⟩ := e.2
  exact ⟨fun i ↦ (e.1 i).1,a,mul_inv_eq_iff_eq_mul.mp p,
    fun _ w ↦ z' _ (mul_inv_eq_iff_eq_mul.mpr w)⟩

end Setup.Uses
end Face
end Onsiteability
