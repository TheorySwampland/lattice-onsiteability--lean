import Onsiteability.TextureConjugation
import Onsiteability.TextureCancel
import Onsiteability.FixedScalar

/-!
# Transporting a scalar action through the genuine texture circuit

The given action is specified on the input sectors, before any unknown
conjugator. The additional requirement concerns individual placed Majorana
operators in the target representation. The link between their signs and
the phase density is a proved identity.
-/

noncomputable section
namespace Onsiteability

theorem ValidCircuit.compose {net : Site → Region} {S : Set Site} {L r t : ℕ} {C W : Circuit}
    (h : ValidCircuit net S L r C) (k : ValidCircuit net S L t W) :
    ValidCircuit net S L (r+t) (C ++ W) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add h.1 k.1,fun l hl ↦ ?_⟩
  exact (List.mem_append.mp hl).elim (fun h' ↦ (h.2 _ h').mono (Nat.le_add_right _ _))
    (fun k' ↦ (k.2 _ k').mono (Nat.le_add_left _ _))

namespace Texture
open SignWord Density Density.Texture

theorem add_phase {P : Op} {C A V : U} {z w : Angle} (hc : Commute C.val P)
    (ha : A.val * P = scalar z * (V.val * P))
    (hv : OnColumn P (C⁻¹ * V * C) (phase w.toMul * V)) :
    (C⁻¹ * A * C).val * P = scalar (z+w) * (V.val * P) := by
  have hh : OnColumn P A (phase z.toMul * V) := by
    change A.val * P = scalar z * V.val * P
    rw [mul_assoc,ha]
  have ht := (hh.right C hc).left C⁻¹
  rw [← mul_assoc C⁻¹ A,mul_assoc (phase _),← mul_assoc C⁻¹ (phase _),
    (phase_central _ _).symm.eq,mul_assoc (phase _),← mul_assoc C⁻¹ V] at ht
  have he := ht.trans (hv.left (phase z.toMul))
  change (C⁻¹ * A * C).val * P = _
  exact (show (C⁻¹ * A * C).val * P = scalar z * (scalar w * V.val) * P from he).trans
    (by rw [scalar_add,mul_assoc,mul_assoc,mul_assoc])

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} (s : Section e) (q : L → B)
  {n d r : ℕ} {net : Site → Region}
  (p : Readout L I net (d*n) d n r)

/-- Input-column equation for a scalar action. -/
def Monomial (e : Extension G B) (p : Readout L I net (d*n) d n r)
    (A V : G → U) (a : B → Density.Rule L Angle) : Prop :=
  ∀ g, ∃ z : Angle, ∀ i, ∃ j, p.label j = e.rightHom g • p.label i ∧
    p.P j * ((V g).val * p.P i) = (V g).val * p.P i ∧
    (A g).val * p.P i = scalar (z + total n (p.label i) (a (e.rightHom g))) *
      ((V g).val * p.P i)

/-- The mode hypothesis in the scalar model is just a local commutation
law on input columns. Label transport comes from Monomial. -/
def Modes (V : G → U) (f : Square n → Address) : Prop :=
  Function.Injective f ∧ Placed net d r f ∧
  ∀ g i v, Rotates (p.P i) (V (lift s g)) (majorana (f v))
    (coeff (omega s) g (q (p.label i (rep v))))

variable {s q p} {a : B → Density.Rule L Angle} {A V : G → U} {f : Square n → Address}

theorem regular (h : Monomial e p A V a) (hm : Modes s q p V f) {W : G →* U}
    (he : ∀ g, W g = V g) : RegularModes s q p W f := by
  refine ⟨hm.1,hm.2.1,fun g i ↦ ?_⟩
  obtain ⟨_,h⟩ := h (lift s g)
  obtain ⟨j,hj,hv,_⟩ := h i
  rw [proj_lift] at hj
  simp only [he]
  exact ⟨⟨j,hj,hv⟩,hm.2.2 g i⟩

theorem transfer [NeZero n] {χ : B → B → Bit} (hq : ∀ g a, q (g • a) = g * q a)
    (hχ : OddEndpoint.Closed χ) (hd : 0 < d) (hn : 2 ≤ n) (hp : 2*(r+d*2)+1 ∣ d*n)
    (h : Monomial e p A V a) (hm : Modes s q p V f) {W : G →* U}
    (hv : Onsite e ((torus (d*n)).sup net) W) (he : ∀ g, W g = V g) :
    ∃ C, ValidCircuit net (torus (d*n)) (d*n) (depth d r) C ∧
      Monomial e p (fun g ↦ (value C)⁻¹ * A g * value C) V
        (fun g ↦ a g + density s q χ g) := by
  obtain ⟨C,hC,hc,ht⟩ := conjugation hq hχ hd hn hp hv (regular h hm he)
  refine ⟨C,hC,fun g ↦ ?_⟩
  obtain ⟨z,hz⟩ := h g
  refine ⟨z,fun i ↦ ?_⟩
  obtain ⟨j,hj,hv,ha⟩ := hz i
  refine ⟨j,hj,hv,?_⟩
  have hu := ht g i
  rw [he] at hu
  rw [total_add,← add_assoc]
  exact add_phase (hc i) ha hu

end Texture
end Onsiteability
