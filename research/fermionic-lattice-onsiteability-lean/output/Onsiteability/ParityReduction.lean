import Onsiteability.ScalarResidue

/-!
# The conditional scalar reduction for the extracted three-class

The premise is a constant primitive for a lift of the given vertex
rule. No implication from disk vanishing to this premise is used.
The output is a family at fixed labels, prior to quantum control.
-/

noncomputable section
namespace Onsiteability
open Face Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

def Face.Setup.ScalarStep (H : Setup S q b C M) (α : VertexPhase B) (d : ℕ) [NeZero d] : Prop :=
  ∀ x y c, Density.Degree.Lifts (inputBits H.rule) x y c → Density.Degree.StrongZero c →
    ∃ u t : Bits B, Erases H.rule d u t ∧
      ∀ (N : ℕ) [NeZero N], M ≤ d*N →
        ∃ L : Setup S q b C (d*N), L.Uses H.rule α ∧
          (∀ g z, BlockAction (zones f.cell D n b r j m d B (N := N)) (L.afterEdges u t g z) 0) ∧
          ∃! δ, L.Diagonal u t δ

variable [Finite B]

theorem Face.Setup.scalar_step (H : Setup S q b C M) (α : VertexPhase B)
    (size : vertexSize b r j m ≤ n)
    (tail : ∀ N ≥ M, ∃ L : Setup S q b C N, L.Uses H.rule α)
    (d : ℕ) [NeZero d] (e : d = Nat.card B) : H.ScalarStep α d := by
  intro x y c l z
  let _ := Fintype.ofFinite B
  have a := Density.Degree.primitive (id : B → B) l z (fun _ _ ↦ rfl)
  have w : ∃ u t, Erases H.rule d u t := by
    rw [e]
    simpa only [Erases,Nat.card_eq_fintype_card] using a
  obtain ⟨u,t,j⟩ := w
  refine ⟨u,t,j,fun N _ hN ↦ ?_⟩
  obtain ⟨L,h⟩ := tail _ hN
  exact ⟨L,h,h.after_even size j,h.diagonal size j⟩

def ParityReduction (s : Section e) (f : Family G) : Prop :=
  ∃ q, RegularCopy e q ∧
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (vertexSize b r j m), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ)
      (S : Mesh s f D j r k m pn v R X a) (C : EdgeRule B) (H : Setup S q b C a)
      (α : VertexPhase B), H.Law α ∧ Face.Descent H.rule ∧
      let d := Nat.card B
      let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
      H.Extraction α d ∧ H.ScalarStep α d

theorem VertexDescent.parity_reduction (h : VertexDescent s f) : ParityReduction s f := by
  obtain ⟨q,hq,D,j,r,k,m,J,d,t⟩ := h
  refine ⟨q,hq,D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨v,R,X,a,S,C,H,α,l,p,y⟩ := t b hb n hn pn sub
  let _ : NeZero (Nat.card B) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  have size := (max_le_iff.mp hn).2
  exact ⟨v,R,X,a,S,C,H,α,l,p,H.extraction α p size y _ rfl,H.scalar_step α size y _ rfl⟩

variable [Finite G]

theorem Admissible.parity_reduction (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : ParityReduction s f :=
  (h.vertex_descent he input).parity_reduction

theorem Vanishing.parity_reduction (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    ParityReduction s f := (z.vertex_descent he h).parity_reduction

end Onsiteability
