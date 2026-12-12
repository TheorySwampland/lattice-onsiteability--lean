import Onsiteability.ProgramDensity
import Onsiteability.FixedImage

/-!
# Correcting a scalar action on an intermediate lattice

The scalar action may have been obtained by a previous quantum circuit.
Only the target, the readout, the mode equations and the scalar columns
are used to construct the next two circuits.
-/

noncomputable section
namespace Onsiteability.Texture
open Density Density.Texture SignWord

variable {G B X : Type} [Group G] [Group B] [MulAction B X]
  {e : Extension G B} {s : Section e} {q : X → B} {L l N n r k : ℕ}
  {net : Site → Region} {A T : G → U} {a : B → Density.Rule X Angle}

def Stage (s : Section e) (q : X → B) (net : Site → Region) (L l n r : ℕ)
    (A T : G → U) (a : B → Density.Rule X Angle) : Prop :=
  ∃ V : G →* U, Onsite e ((torus L).sup net) V ∧ (∀ g, V g = T g) ∧
    ∃ (I : Type) (_ : Fintype I) (p : Readout X I net L l n r) (f : Square n → Address),
      Function.Injective f ∧ Placed net l r f ∧
      (∀ g i v, Rotates (p.P i) (T (lift s g)) (majorana (f v))
        (coeff (omega s) g (q (p.label i (rep v))))) ∧
      ∀ g, ∃ z : Angle, ∀ i, ∃ j, p.label j = e.rightHom g • p.label i ∧
        p.P j * ((T g).val * p.P i) = (T g).val * p.P i ∧
        (A g).val * p.P i = scalar (z + total n (p.label i) (a (e.rightHom g))) *
          ((T g).val * p.P i)

def finalCost (l r k : ℕ) := depth l r + coloringBound (r+l*k)

theorem Stage.correct {χ : B → B → Bit} (h : Stage s q net L l (N*n) r A T a)
    (eq : L = l*(N*n)) (hq : ∀ g x, q (g • x) = g * q x) (hc : OddEndpoint.Closed χ)
    {F : Density.Rule X Angle} {z : B → Angle}
    (hf : ∀ x y : Config X, (∀ t ∈ box k, x t = y t) → evaluate x F = evaluate y F)
    (hp : ∀ x, Periodic (N*n) x → ∀ g,
      total (N*n) x (recenter (fun g ↦ a g + density s q χ g) z g) =
        blocked N n (g • x) F - blocked N n x F)
    (hl : 0 < l) (hN : 0 < N) (hn : 2 ≤ N*n)
    (hfirst : 2*(r+l*2)+1 ∣ L) (hlast : 2*(r+l*k)+1 ∣ L) :
    ∃ C : Circuit, ValidCircuit net (torus L) L (finalCost l r k) C ∧
      ∀ g, ∃ y : Angle, (value C)⁻¹ * A g * ((value C)⁻¹)⁻¹ = phase y.toMul * T g := by
  subst L
  let _ : NeZero (N*n) := ⟨by omega⟩
  obtain ⟨V,v,hv,I,i,p,f,u,b,c,y⟩ := h
  have m : Modes s q p T f := ⟨u,b,c⟩
  have t : Monomial e p A T a := y
  obtain ⟨P,valid,j⟩ := transfer hq hc hl hn hfirst t m v hv
  obtain ⟨S,d,y'⟩ := (j.recentered z).finalize hf hp (Nat.mul_pos hl (by omega)) (Nat.mul_pos hl hN)
    hlast le_rfl
  refine ⟨P++S,valid.compose d,fun g ↦ ?_⟩
  obtain ⟨w,w'⟩ := y' g
  refine ⟨w,?_⟩
  rw [value_append,← w']
  group

end Onsiteability.Texture
