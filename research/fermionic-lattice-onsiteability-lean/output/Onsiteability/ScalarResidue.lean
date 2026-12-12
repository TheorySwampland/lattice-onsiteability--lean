import Onsiteability.EvenControl

/-!
# A scalar residue for each full label vector after the two corrections

The same diagonal phase is evaluated in the quotient equation and at
all lifts of a given group element. It has the exact output cocycle law.
-/

noncomputable section
namespace Onsiteability.Face
open Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}

def blockLetter (d : ℕ) [NeZero d] (i : Texture.Square N) (z : Grid (d*N) → B) :=
  z (blockEquiv d N (i,(⟨0,NeZero.pos d⟩,⟨0,NeZero.pos d⟩)))

theorem blockLetter_smul (i : Texture.Square N) (g : B) (z : Grid (d*N) → B) :
    blockLetter d i (g • z) = g * blockLetter d i z := rfl

namespace Setup
variable (L : Setup S q b C (d*N))

def lastGate (u t : Bits B) :=
  evenControl (zones f.cell D n b r j m d B (N := N)) (L.afterEdges u t) (blockLetter d)

def conjugator (u t : Bits B) (z : Grid (d*N) → B) :=
  L.throughEdges u t z * L.lastGate u t z

def Diagonal (u t : Bits B) (δ : B → (Grid (d*N) → B) → Phase) : Prop :=
  let J := L.conjugator u t
  (∀ z, LocalEven ((torus (2*n*(d*N))).sup (balanced f.cell D B)) (J z)) ∧
  (∀ g z, output s L.A L.T J g z = phase (δ g z)) ∧
  (∀ g h z, δ (g*h) z = δ g z * δ h (g⁻¹ • z)) ∧
  ∀ g z, (J z)⁻¹ * L.A g * J ((e.rightHom g)⁻¹ • z) = phase (δ (e.rightHom g) z) * L.T g

namespace Uses
variable {L : Setup S q b C (d*N)} (h : L.Uses V α) (size : vertexSize b r j m ≤ n)
include h size

theorem after_mul (u t : Bits B) (g k : B) (z : Grid (d*N) → B) :
    L.afterEdges u t (g*k) z =
      L.afterEdges u t g z * act (L.T (lift s g)) (L.afterEdges u t k (g⁻¹ • z)) :=
  output_mul s (L.pad.input.2.trans L.pad.ref.2.symm)
    (fun z ↦ by rw [L.pad.ref.2]; exact (h.through_local size u t z).commutes_parity) g k z

variable (x : Erases V d u t)
include x

theorem last_local (z : Grid (d*N) → B) :
    LocalEven (Finset.univ.sup (zones f.cell D n b r j m d B (N := N))) (L.lastGate u t z) :=
  BlockAction.control_local (zone_disjoint pn (NeZero.pos d))
    (h.after_even size x) (blockLetter d) z

theorem output_scalar (g : B) (z : Grid (d*N) → B) :
    ∃! a : Phase, output s L.A L.T (L.conjugator u t) g z = phase a := by
  unfold conjugator
  rw [output_append]
  exact BlockAction.scalar_change (zone_disjoint pn (NeZero.pos d))
    (h.after_even size x) (R := fun g ↦ L.T (lift s g))
    (fun _ ↦ (L.pad.ref.1 _).2) (fun _ ↦ L.zone_reference _)
    (h.after_mul size u t) (blockLetter d) blockLetter_smul g z

theorem diagonal : ∃! δ, L.Diagonal u t δ := by
  choose δ q using fun g z ↦ (h.output_scalar size x g z).exists
  have f (z : Grid (d*N) → B) : LocalEven ((torus (2*n*(d*N))).sup (balanced f.cell D B))
      (L.conjugator u t z) := (h.through_local size u t z).mul
        ((h.last_local size x z).mono (zone_sub pn _ _ _ _ _ _ _ _ _))
  have c (z) : Commute (L.T (parity e)) (L.conjugator u t z) := by
    rw [L.pad.ref.2]
    exact (f z).commutes_parity
  have p := L.pad.input.2.trans L.pad.ref.2.symm
  refine ⟨δ,⟨f,q,fun g k z ↦ ?_,fun g z ↦ ?_⟩,?_⟩
  · apply phase_injective
    rw [← q,output_mul s p c,q,q,Pentagon.act_comm (phase_central _ _).symm,map_mul]
  · apply mul_inv_eq_iff_eq_mul.mp
    rw [← output_eval s p c,q]
  · intro δ' h'
    funext g z
    exact phase_injective ((h'.2.1 g z).symm.trans (q g z))

end Uses
end Setup
end Onsiteability.Face
