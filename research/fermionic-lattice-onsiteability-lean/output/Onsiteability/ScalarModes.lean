import Onsiteability.TextureScalar

/-!
# Stable onsiteability for scalar actions with placed graded modes

The hypotheses concern a target's action on individual modes and the
input's phases on periodic label sectors. The proof builds the texture
and the final scalar conjugator, and then removes the volume character.
-/

noncomputable section
namespace Onsiteability.Texture
open Density Density.Texture

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} (s : Section e) (F : Family G) (q : L → B)
  (a : B → Density.Rule L Angle)

/-- A periodic scalar input with specified local Majoranas in the target.
This condition refers to the original operators, with no conjugator. -/
def ScalarModesAt (d n r : ℕ) : Prop :=
  ∃ (b : Blocking (d*n)) (v u : Site → G →* U), b.Bounded r ∧
    (∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) ∧
      Reference e (b.auxiliary x) (v x) ∧ Onsite e (b.enlarged F.cell x) (u x)) ∧
    ∃ (I : Type) (_ : Fintype I) (p : Readout L I (b.net F.cell) (d*n) d n r)
      (f : Square n → Address), Modes s q p (b.product u) f ∧
      Monomial e p (fun g ↦ F.op (d*n) g * b.product v g) (b.product u) a

def ScalarModes : Prop :=
  ∃ d M r : ℕ, 0 < d ∧ F.cell.q ∣ d ∧ ∀ n, M ≤ n → ScalarModesAt s F q a d n r

variable {s F q a} {net : Site → Region} {d r n k N t : ℕ}
  {p : Readout L I net (d*n) d n r} {A V : G → U}

/-- A label-independent scalar may be subtracted from each density. -/
theorem Monomial.recentered (h : Monomial e p A V a) (z : B → Angle) :
    Monomial e p A V (recenter a z) := by
  intro g
  obtain ⟨b,hb⟩ := h g
  refine ⟨b+n^2 • z (e.rightHom g),fun i ↦ ?_⟩
  obtain ⟨j,hj,hv,ha⟩ := hb i
  refine ⟨j,hj,hv,?_⟩
  rw [recenter,total_sub,total_const,
    show ∀ x y : Angle, b+x+(y-x) = b+y from fun _ _ ↦ by abel,ha]

theorem Monomial.finalize {p : Readout L I net (d*(N*n)) d (N*n) r}
    (h : Monomial e p A V a) {f : Density.Rule L Angle}
    (hf : ∀ x y : Config L, (∀ z ∈ box k, x z = y z) → evaluate x f = evaluate y f)
    (hp : ∀ x, Density.Periodic (N*n) x → ∀ g, total (N*n) x (a g) =
      blocked N n (g • x) f - blocked N n x f)
    (hL : 0 < d*(N*n)) (hd : 0 < d*N) (hperiod : 2*(r+d*k)+1 ∣ d*(N*n))
    (ht : coloringBound (r+d*k) ≤ t) :
    ∃ C, ValidCircuit net (torus (d*(N*n))) (d*(N*n)) t C ∧
      ∀ g, ∃ z : Angle, (value C)⁻¹ * A g * ((value C)⁻¹)⁻¹ = phase z.toMul * V g := by
  obtain ⟨C,hC,hc⟩ := p.circuit f hf hL (Nat.mul_assoc d N n).symm hd hperiod ht
  refine ⟨C,hC,fun g ↦ ?_⟩
  obtain ⟨z,hz⟩ := h g
  refine ⟨z,p.toResolution.conjugate_diagonal hc (fun i ↦ ?_)⟩
  obtain ⟨j,hj,hv,h⟩ := hz i
  refine ⟨j,hv,?_⟩
  rw [h,hp _ (p.periodic i),hj]

theorem ScalarModesAt.onsite {χ : B → B → Bit}
    (h : ScalarModesAt s F q a d (N*n) r)
    (hq : ∀ g a, q (g • a) = g * q a) (hχ : OddEndpoint.Closed χ)
    {f : Density.Rule L Angle} {z : B → Angle}
    (hf : ∀ x y : Config L, (∀ z ∈ box k, x z = y z) → evaluate x f = evaluate y f)
    (hp : ∀ x, Density.Periodic (N*n) x → ∀ g,
      total (N*n) x (recenter (fun g ↦ a g + density s q χ g) z g) =
        blocked N n (g • x) f - blocked N n x f)
    (hL : 0 < d*(N*n)) (hd : 0 < d) (hN : 0 < N) (hn : 2 ≤ N*n)
    (hcolor : 2*(r+d*2)+1 ∣ d*(N*n)) (hperiod : 2*(r+d*k)+1 ∣ d*(N*n))
    (hr : r ≤ t) (ht : coloringBound (r+d*k) ≤ t) :
    OnsiteAdAt e F (t + depth d r) (d*(N*n)) := by
  let _ : NeZero (N*n) := ⟨by omega⟩
  obtain ⟨b,v,u,hb,hv,J,inst,p,f',hm,ha⟩ := h
  obtain ⟨W,hW,he⟩ := b.target_rep F.cell (fun i hi ↦ (hv i hi).2.2)
  obtain ⟨C,hC,htx⟩ := transfer hq hχ hd hn hcolor ha hm hW he
  obtain ⟨S,hS,hf'⟩ := (htx.recentered z).finalize hf hp hL (Nat.mul_pos hd hN) hperiod ht
  refine ⟨b,v,u,adjCircuit S ++ adjCircuit C,hb.mono (hr.trans (Nat.le_add_right ..)),
    hv,hS.adj.compose hC.adj,fun g X _ ↦ ?_⟩
  obtain ⟨w,hg⟩ := hf' g
  rw [value_append,adjCircuit_value,adjCircuit_value,mul_inv_rev,inv_inv,
    mul_assoc (value S)⁻¹ (value C)⁻¹,← mul_assoc,mul_assoc (value S)⁻¹ _ (value C),
    hg,conjugate_mul,conjugate_scalar]

end Onsiteability.Texture
