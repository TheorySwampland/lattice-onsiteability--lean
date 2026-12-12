import Onsiteability.TextureCircuit
import Onsiteability.SectionOffset

/-!
# Exact periodic conjugation by the texture circuit

The target representation transports labels and rotates individual
Majoranas on each input column. Neither a circuit for the correction nor
an intertwining identity for the texture is part of the assumptions.
The result holds for every element of the full parity extension.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density Density.Texture

theorem move_column {P Q : Op} {C u v V : U} {z : Angle}
    (hi : OnColumn P C u) (hj : OnColumn Q C v) (hv : Q * (V.val * P) = V.val * P)
    (h : OnColumn P (V*u) (phase z.toMul * (v*V))) :
    OnColumn P (C⁻¹ * V * C) (phase z.toMul * V) := by
  have he : OnColumn P (v*V) (C*V) := by
    change v.val * V.val * P = C.val * V.val * P
    have hh := congrArg (fun X ↦ X * (V.val * P)) (show C.val * Q = v.val * Q from hj)
    simpa only [mul_assoc,hv] using hh.symm
  have hh := ((hi.left V).trans (h.trans (he.left (phase z.toMul)))).left C⁻¹
  rw [← mul_assoc,← mul_assoc C⁻¹ (phase _),(phase_central _ _).symm.eq,
    mul_assoc (phase _),inv_mul_cancel_left] at hh
  exact hh

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} (s : Section e) (q : L → B)
  {n d r : ℕ} [NeZero n] {net : Site → Region}
  (p : Readout L I net (d*n) d n r) (V : G →* U) (f : Square n → Address)

/-- Only single-mode rotation laws and label transport on the given
readout. In particular there is no density or second cocycle in this test. -/
def RegularModes : Prop :=
  Function.Injective f ∧ Placed net d r f ∧
  ∀ g : B, ∀ i,
    (∃ j, p.label j = g • p.label i ∧
      p.P j * ((V (lift s g)).val * p.P i) = (V (lift s g)).val * p.P i) ∧
    ∀ v, Rotates (p.P i) (V (lift s g)) (majorana (f v))
      (coeff (omega s) g (q (p.label i (rep v))))

variable {s q p V f} {χ : B → B → Bit}

omit [NeZero n] in
theorem RegularModes.commutes (h : RegularModes s q p V f) (v : Square n) (j : I) :
    Commute (majorana (f v)).val (p.P j) := (h.2.2 1 j |>.2 v).1

theorem kernel_transfer {R : Region} {C : U} {P : Op} {z : Angle} (hc : LocalEven R C)
    (hv : Onsite e R V) (s : Section e) (g : G)
    (h : OnColumn P (C⁻¹ * V (lift s (e.rightHom g)) * C)
      (phase z.toMul * V (lift s (e.rightHom g)))) :
    OnColumn P (C⁻¹ * V g * C) (phase z.toMul * V g) := by
  have hg : g = e.inl (multiplier s g 1) * lift s (e.rightHom g) := by
    simpa only [lift_one,mul_one] using multiplier_spec s g 1
  have he : V g = kernelRep R (multiplier s g 1) * V (lift s (e.rightHom g)) := by
    conv_lhs => rw [hg,map_mul,← parityPower_map,hv.2]
    rfl
  rw [he,← mul_assoc C⁻¹,(hc.inv.commutes_kernel _).symm.eq,
    mul_assoc (kernelRep R _),mul_assoc (kernelRep R _),← mul_assoc (phase _),(phase_central _ _).eq,
    mul_assoc (kernelRep R _)]
  exact h.left _

/-- Formula (6) as an exact operator equality on every input column.
One common circuit covers all labels and all g, including parity. -/
theorem conjugation (hq : ∀ g a, q (g • a) = g * q a) (hχ : OddEndpoint.Closed χ)
    (hd : 0 < d) (hn : 2 ≤ n) (hp : 2*(r+d*2)+1 ∣ d*n)
    (hv : Onsite e ((torus (d*n)).sup net) V) (h : RegularModes s q p V f) :
    ∃ C, ValidCircuit net (torus (d*n)) (d*n) (depth d r) C ∧
      (∀ i, Commute (value C).val (p.P i)) ∧
      ∀ g i, OnColumn (p.P i) ((value C)⁻¹ * V g * value C)
        (phase (total n (p.label i) (density s q χ (e.rightHom g))).toMul * V g) := by
  obtain ⟨C,hC,hc⟩ := circuit q χ p hd hn hp h.1 h.2.1 h.commutes
  have hvv (i) : Commute (value C).val (p.P i) := by
    change (value C).val * p.P i = p.P i * (value C).val
    apply p.toResolution.ext_right
    intro j
    have ht := (unit_rotates (X n) (Y n) (h.2.2 1 j).2 (assignment q χ (p.label j))).1
    rw [mul_assoc,mul_assoc (p.P i),show (value C).val * p.P j = _ from hc j]
    by_cases e : i = j
    · subst j
      rw [p.idem,show (value C).val * p.P i = _ from hc i,← mul_assoc,ht.symm.eq,
        mul_assoc,p.idem]
    · have hu' := (unit_rotates (X n) (Y n) (h.2.2 1 i).2 (assignment q χ (p.label j))).1
      rw [p.orthogonal _ _ e,mul_zero,← mul_assoc,hu'.symm.eq,mul_assoc,p.orthogonal _ _ e,mul_zero]
  refine ⟨C,hC,hvv,fun g i ↦ ?_⟩
  · apply kernel_transfer hC.local_value hv s
    obtain ⟨⟨j,hj,hV⟩,ht⟩ := h.2.2 (e.rightHom g) i
    apply move_column (hc i) (hc j) hV
    rw [hj]
    exact periodic_column s q hq hχ (p.periodic i) hn h.1 _ ht

end Onsiteability.Texture
