import Onsiteability.Recode
import Onsiteability.TextureScalar

/-!
# Transport of the full local tests across a bosonic recoding

This coordinate change fixes all CAR generators, including odd elements.
It sends the minimal invariant ray to a minimal invariant ray, with the
same phase-one condition. The representation on the original physical
factors is dealt with separately.
-/

noncomputable section
namespace Onsiteability

def BosonChange (w : U) : Prop := w*w = 1 ∧ ∃ A, LocalEven (∅,A) w

theorem act_val (w u : U) : (act w u).val = conjugate w u.val := rfl

theorem act_scale (w : U) (a : Angle) : conjugate w (scalar a) = scalar a :=
  (conjugate w).toAlgEquiv.commutes _

namespace BosonChange

variable {w : U} {R S : Region} (h : BosonChange w)
  {G B : Type} [Group G] [Group B] {e : Extension G B} {V : G →* U}

include h

theorem fixes_mode (x : Address) : conjugate w (majorana x).val = (majorana x).val := by
  obtain ⟨_,A,hw⟩ := h
  exact hw.fixes (S := ({x},∅)) (by simp [Separate]) (majorana_mem (by simp))

theorem fixes_fermion (hf : R.2 = ∅) (X : Op) (hx : X ∈ localAlg R) : conjugate w X = X := by
  obtain ⟨_,A,hw⟩ := h
  exact hw.fixes (by simp [Separate,hf]) hx

theorem fixes_parity (R : Region) :
    conjugate w (regionParity R).val = (regionParity R).val :=
  h.fixes_fermion (R := (R.1,∅)) rfl _ (regionParity_local _).1

theorem twice (X : Op) : conjugate w (conjugate w X) = X := by
  rw [← conjugate_mul,h.1,conjugate_one]

theorem preserves_even {X : Op} (hx : IsEven X) : IsEven (conjugate w X) := by
  obtain ⟨_,A,hw⟩ := h
  unfold IsEven at *
  rw [conjugate_apply,map_mul,map_mul,map_star,hw.2,hx]

theorem maps_even (hc : Carries w R S) {u : U} (hu : LocalEven R u) :
    LocalEven S (act w u) := ⟨hc _ hu.1,h.preserves_even hu.2⟩

theorem onsite (hc : Carries w R S) (he : R.1 = S.1) (hv : Onsite e R V) :
    Onsite e S ((MulAut.conj w).toMonoidHom.comp V) := by
  refine ⟨fun g ↦ h.maps_even hc (hv.1 g),?_⟩
  change act w (V (parity e)) = _
  apply Subtype.ext
  rw [act_val,hv.2,h.fixes_parity]
  simp only [regionParity,he]

theorem reference (hc : Carries w R S) (hb : Carries w S R) (he : R.1 = S.1)
    (hv : Reference e R V) : Reference e S ((MulAut.conj w).toMonoidHom.comp V) := by
  obtain ⟨P,hp,hn,ha,hi,ht,hk,_,hv⟩ := hv
  have hm (g : G) : (act w (V g)).val * conjugate w P = conjugate w P := by
    rw [act_val,← map_mul,hv]
  refine ⟨conjugate w P,hc _ hp,(map_ne_zero_iff _ (conjugate w).injective).mpr hn,
    by rw [← map_star,ha],by rw [← map_mul,hi],?_,?_,hm _,hm⟩
  · intro X hx
    obtain ⟨z,hz⟩ := ht _ (hb _ hx)
    have hz' := congrArg (conjugate w) hz
    rw [map_mul,map_mul,h.twice,map_smul] at hz'
    exact ⟨z,hz'⟩
  · have hk' := congrArg (conjugate w) hk
    rw [map_mul,h.fixes_parity] at hk'
    simpa only [regionParity,he] using hk'

theorem rotates {P : Op} {u : U} {x : Address} {t : Density.Texture.F₂}
    (ht : SignWord.Rotates P u (majorana x) t) :
    SignWord.Rotates (conjugate w P) (act w u) (majorana x) t := by
  have hh := congrArg (conjugate w) (show (majorana x).val * P = P * (majorana x).val from ht.1.eq)
  rw [map_mul,map_mul,h.fixes_mode] at hh
  have he := congrArg (conjugate w) (show u.val * (majorana x).val * P =
    scalar (Density.Texture.sign t) * ((majorana x).val * u.val) * P from ht.2)
  simp only [map_mul,h.fixes_mode,act_scale] at he
  exact ⟨hh,he⟩

end BosonChange
end Onsiteability
