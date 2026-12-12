import Onsiteability.JointReadout
import Onsiteability.PackWitness
import Onsiteability.Reference

/-!
# Local regular columns for every newly added mode

One bosonic quotient label at an anchor suffices for an arbitrary number
of new complex modes there. The sign here is computed on the input label,
as required by the texture formula.
-/

noncomputable section
namespace Onsiteability.Pack
open Density.Texture

variable {G B : Type} [Group G] [Group B] [Fintype B] [DecidableEq B]
  {e : Extension G B} (s : Section e) (he : Central e)
  {R : Region} (m : MatrixFactor (localAlg R) B)

theorem regular_projection (g : G) (b : B) :
    conjugate (regularRep s m he g) (m.E b b) =
      m.E (e.rightHom g * b) (e.rightHom g * b) := by
  have h := regularRep_entry s he m g b b (one_mem (localAlg R))
  rw [one_mul,mul_one] at h
  have hh : (regularRep s m he g).val * m.E b b =
      m.E (e.rightHom g * b) (e.rightHom g * b) * (regularRep s m he g).val := by
    rw [h,regularRep_val,MatrixFactor.column,Finset.mul_sum,Finset.sum_eq_single b]
    · rw [← mul_assoc,(m.comm _ _ _ (kernelRep_local _ _).1).eq,mul_assoc,m.mul,ite_eq_left rfl]
    · intro i _ hi
      rw [← mul_assoc,(m.comm _ _ _ (kernelRep_local _ _).1).eq,mul_assoc,m.mul,
        ite_eq_right (fun h ↦ hi (mul_left_cancel h).symm),mul_zero]
    · simp
  rw [conjugate_apply,hh,mul_assoc,(regularRep s m he g).property.2,mul_one]

theorem inverse_rotation {x : Address} (hx : x ∈ R.1) (g b : B) :
    conjugate ((regularRep s m he (lift s g))⁻¹) (majorana x).val * m.E b b =
    scalar (sign (coeff (omega s) g b)) * ((majorana x).val * m.E b b) := by
  have hm : multiplier s (lift s g) b = omega s g b :=
    multiplier_unique _ _ _ (by rw [proj_lift,lift_mul])
  rw [← map_inv]
  change (act (regularRep s m he (lift s g)⁻¹) (majorana x)).val * _ = _
  rw [← twist_mul_c]
  change (majoranaTwist _ _ _).val * (majorana x).val * _ = _
  rw [regular_twist s he m hx,inv_inv,mul_assoc,
    m.column_entry _ _ _ _ (majorana_mem hx),hm,mul_assoc]
  rfl

variable {z : Address} (hz : z ∉ R.2) (σ : B ≃ Fin (level z + 1))

def labelResolution : Resolution (∅,{z}) B where
  P i := spin z (σ i) (σ i)
  mem _ := spin_mem (by simp) _ _
  even _ := grade_spin _ _ _
  adj _ := star_spin _ _ _
  idem i := by
    let h := labelFactor (R := (⊥ : Region)) (x := z) (by simp) σ
    exact (h.mul i i i i).trans (ite_eq_left rfl)
  orthogonal i j h := by
    let k := labelFactor (R := (⊥ : Region)) (x := z) (by simp) σ
    exact (k.mul i i j j).trans (ite_eq_right h)
  total := (labelFactor (R := (⊥ : Region)) (x := z) (by simp) σ).total

/-- A sitewise statement about a fresh label resolution, independent of
the old onsite action and its readout. -/
def LocalColumn (T : Region) (v : G →* U) (p : Resolution (∅,{z}) B) : Prop :=
  (∀ g b, conjugate (v g) (p.P b) = p.P (e.rightHom g * b)) ∧
  ∀ x ∈ T.1, ∀ g b, conjugate ((v (lift s g))⁻¹) (majorana x).val * p.P b =
    scalar (sign (coeff (omega s) g b)) * ((majorana x).val * p.P b)

include he in
theorem site_action (a : Device) (k : ℕ) (i : Site) :
    let d := Nat.card B
    ∃ (V : G →* U) (p : Resolution (∅,{label d i}) B),
      Onsite e (add a k d i) V ∧ Reference e (add a k d i) V ∧
      LocalColumn s (add a k d i) V p := by
  intro d
  let T : Region := ((Finset.range k).image (mode a i),∅)
  have hx : label d i ∉ T.2 := by simp [T]
  have hn : 0 < Nat.card B := Nat.card_pos
  have hd : Fintype.card B = level (label d i) + 1 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card B = Nat.card B - 1 + 1
    omega
  let σ := Fintype.equivFinOfCardEq hd
  have eq : add a k d i = T ⊔ (∅,{label d i}) := by simp [add,T]
  refine ⟨regularRep s (labelFactor hx σ) he,labelResolution σ,
    eq.symm ▸ regularRep_onsite s he hx σ,eq.symm ▸ regularRep_reference s he hx σ,?_,?_⟩
  · exact regular_projection s he (labelFactor hx σ)
  · exact fun _ hx' ↦ inverse_rotation s he (labelFactor hx σ) hx'

end Onsiteability.Pack
