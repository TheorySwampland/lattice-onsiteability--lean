import Onsiteability.ExplicitBlock

/-!
# The explicit last correction gives an exact scalar residue

Choosing the explicit translates can change the resulting scalar.
The proof recomputes it from the controlled product.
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

def ScalarLaw {Z : Type} [MulAction B Z] (s : Section e) (A T : G →* U)
    (J : Z → U) (δ : B → Z → Phase) : Prop :=
  (∀ g z, output s A T J g z = phase (δ g z)) ∧
  (∀ g h z, δ (g*h) z = δ g z * δ h (g⁻¹ • z)) ∧
  ∀ g z, (J z)⁻¹ * A g * J ((e.rightHom g)⁻¹ • z) = phase (δ (e.rightHom g) z) * T g

theorem scalar_law {Z : Type} [MulAction B Z] {A T : G →* U} {J : Z → U}
    (p : A (parity e) = T (parity e)) (a : ∀ z, Commute (T (parity e)) (J z))
    (l : ∀ g z, ∃ c, output s A T J g z = phase c) :
    ∃! δ, ScalarLaw s A T J δ := by
  choose δ q using l
  refine ⟨δ,⟨q,fun g k z ↦ ?_,fun g z ↦ ?_⟩,?_⟩
  · apply phase_injective
    rw [← q,output_mul s p a,q,q,Pentagon.act_comm (phase_central _ _).symm,map_mul]
  · apply mul_inv_eq_iff_eq_mul.mp
    rw [← output_eval s p a,q]
  · intro δ' h'
    funext g z
    exact phase_injective ((h'.1 g z).symm.trans (q g z))

namespace Setup
variable (L : Setup S q b C (d*N))

def explicitLast (V : VertexRule B) (u t : Bits B) (z : Grid (d*N) → B) :=
  Parallel.over Finset.univ (blockGate s q n d L.W V u t z)

def explicitControl (V : VertexRule B) (u t : Bits B) (z : Grid (d*N) → B) :=
  L.throughEdges u t z * L.explicitLast V u t z

namespace Uses
variable {L : Setup S q b C (d*N)} (h : L.Uses V α) (hq : RegularCopy e q)
  (size : vertexSize b r j m ≤ n) (e' : Erases V d u t)
include h hq size e'

theorem explicit_at (z : Grid (d*N) → B) :
    let K := zones f.cell D n b r j m d B (N := N)
    LocalEven (Finset.univ.sup K) (L.explicitLast V u t z) ∧
    ∀ i, Cut.AgreesOn (L.explicitLast V u t z) (L.afterEdges u t (blockLetter d i z) z) (K i) := by
  let K := zones f.cell D n b r j m d B (N := N)
  let C := blockGate s q n d L.W V u t z
  have p (i) (_ : i ∈ Finset.univ) : LocalEven (K i) (C i) :=
    (h.block_unit hq size e' (blockLetter d i z) z i).1
  refine ⟨Parallel.local_over p,fun i X hx ↦ ?_⟩
  have a := Parallel.on_one (fun i _ j _ ↦ zone_disjoint pn (NeZero.pos d) i j) p
    (Finset.mem_univ i)
  exact (a X hx).trans ((h.block_unit hq size e' (blockLetter d i z) z i).2 X hx).symm

theorem explicit_scalar (g : B) (z : Grid (d*N) → B) :
    ∃ c, output s L.A L.T (L.explicitControl V u t) g z = phase c := by
  let K := zones f.cell D n b r j m d B (N := N)
  let F := L.explicitLast V u t
  let Z := L.afterEdges u t
  let w := L.T (lift s g)
  let a := (F z)⁻¹ * Z g z * act w (F (g⁻¹ • z))
  have l := h.explicit_at hq size e'
  have k := L.zone_reference (lift s g)
  have p := Carries.family (t := K) (I := Finset.univ) (fun i _ ↦ (k i).carries)
  have m : LocalEven (Finset.univ.sup K) a :=
    ((l z).1.inv.mul (h.after_even size e' g z).localEven).mul
      (p.act_even (L.pad.ref.1 _).2 (l (g⁻¹ • z)).1)
  have eq : Cut.AgreesOn a 1 (Finset.univ.sup K) := by
    refine Cut.AgreesOn.family fun i _ X hx ↦ ?_
    have y : Z g z * act w (Z (blockLetter d i (g⁻¹ • z)) (g⁻¹ • z)) = Z (blockLetter d i z) z := by
      dsimp only [Z,w]
      rw [← h.after_mul size,blockLetter_smul,mul_inv_cancel_left]
    have one : Cut.AgreesOn (Z g z * act w (Z (blockLetter d i (g⁻¹ • z)) (g⁻¹ • z)))
        (Z (blockLetter d i z) z) (K i) := fun X _ ↦ congrArg (fun b ↦ conjugate b X) y
    rw [conjugate_one]
    exact one.cancel_edge ((l z).2 i) ((l (g⁻¹ • z)).2 i) (k i).inv.carries X hx
  unfold explicitControl
  rw [output_append]
  exact scalar_unitary_of_empty
    (m.trim (S := Finset.univ.sup K) (by simp) (fun X hx ↦ (eq X hx).trans (conjugate_one X)))

theorem explicit_law :
    (∀ z, LocalEven ((torus (2*n*(d*N))).sup (balanced f.cell D B)) (L.explicitControl V u t z)) ∧
      ∃! δ, ScalarLaw s L.A L.T (L.explicitControl V u t) δ := by
  have p (z) : LocalEven ((torus (2*n*(d*N))).sup (balanced f.cell D B))
      (L.explicitControl V u t z) := (h.through_local size u t z).mul
        ((h.explicit_at hq size e' z).1.mono (zone_sub pn _ _ _ _ _ _ _ _ _))
  exact ⟨p,scalar_law (L.pad.input.2.trans L.pad.ref.2.symm)
    (fun z ↦ by rw [L.pad.ref.2]; exact (p z).commutes_parity) (h.explicit_scalar hq size e')⟩

end Uses
end Setup
end Face
end Onsiteability
