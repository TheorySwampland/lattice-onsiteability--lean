import Onsiteability.QuantumProgram
import Onsiteability.ParityReduction

/-! # A uniform quantum program conditional on the actual three-class -/

noncomputable section
namespace Onsiteability
open Face Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}


variable [Finite B]

def Face.Setup.QuantumStep (H : Setup S q b C M) (α : VertexPhase B) (d : ℕ) [NeZero d] : Prop :=
  ∀ x y c, Density.Degree.Lifts (inputBits H.rule) x y c → Density.Degree.StrongZero c →
    ∃ u t : Bits B, Erases H.rule d u t ∧ ∃ a : ℕ, Bounds a u t ∧
      ∀ (N : ℕ) [NeZero N], M ≤ d*N → 2 ≤ N → colorsPeriod n 0 (reach a d) ∣ 2*n*(d*N) →
        ∃ L : Setup S q b C (d*N), L.Uses H.rule α ∧
          let _ := Fintype.ofFinite B
          ∃ (I : Type) (_ : Fintype I) (p : Letters e (2*n*(d*N)) I), ∃ W δ,
            L.QuantumAt H.rule u t a p W δ

theorem Face.Setup.ScalarStep.quantum (he : Central e) (hq : RegularCopy e q)
    (size : vertexSize b r j m ≤ n) {H : Setup S q b C M} {α : VertexPhase B} {d : ℕ}
    [NeZero d] (t : H.ScalarStep α d) : H.QuantumStep α d := by
  intro x y c l z
  obtain ⟨u,t,g,w⟩ := t x y c l z
  obtain ⟨a,y⟩ := bounds u t
  refine ⟨u,t,g,a,y,fun N _ hN p2 hcol ↦ ?_⟩
  obtain ⟨L,h,_⟩ := w N hN
  let _ := Fintype.ofFinite B
  obtain ⟨I,i,⟨p⟩⟩ := letters s he (2*n*(d*N))
  exact ⟨L,h,I,i,p,h.quantum hq size g y hcol p2 p⟩

theorem Face.schedulable (n a d M : ℕ) [NeZero d] :
    ∃ t > 0, ∀ N ≥ max 2 M, t ∣ N →
      M ≤ d*N ∧ 2 ≤ N ∧ colorsPeriod n 0 (reach a d) ∣ 2*n*(d*N) := by
  refine ⟨colorsPeriod n 0 (reach a d),Nat.succ_pos _,fun N y z ↦ ?_⟩
  obtain ⟨p,k⟩ := max_le_iff.mp y
  exact ⟨k.trans (Nat.le_mul_of_pos_left N (NeZero.pos d)),p,dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right z d) _⟩

def QuantumReduction (s : Section e) (f : Family G) : Prop :=
  ∃ q, RegularCopy e q ∧
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (vertexSize b r j m), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ)
      (S : Mesh s f D j r k m pn v R X a) (C : EdgeRule B) (H : Setup S q b C a)
      (α : VertexPhase B), H.Law α ∧ Face.Descent H.rule ∧
      let d := Nat.card B
      let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
      H.Extraction α d ∧ H.QuantumStep α d

theorem ParityReduction.quantum (h : ParityReduction s f) (he : Central e) :
    QuantumReduction s f := by
  obtain ⟨q,hq,D,j,r,k,m,J,d,t⟩ := h
  refine ⟨q,hq,D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨v,R,X,a,S,C,H,α,l,p,y,z⟩ := t b hb n hn pn sub
  let _ : NeZero (Nat.card B) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  exact ⟨v,R,X,a,S,C,H,α,l,p,y,z.quantum he hq (max_le_iff.mp hn).2⟩

variable [Finite G]

theorem Admissible.quantum_reduction (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : QuantumReduction s f :=
  (h.parity_reduction he input).quantum he

theorem Vanishing.quantum_reduction (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    QuantumReduction s f := (z.parity_reduction he h).quantum he

end Onsiteability
