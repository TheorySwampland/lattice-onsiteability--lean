import Onsiteability.FixedImage

/-!
# Changing the section in the correction image

Multiplying the lifting section by a parity one-cochain changes the
specific four-sign by the coboundary of its cup with the *same* binary
two-cocycle. All cochains are kept unnormalized.
-/

noncomputable section
namespace Onsiteability
open Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s t : Section e) {χ : B → B → Bit}

def offsetCup (χ : B → B → Bit) (g h k : B) : Angle :=
  sign ((offset s t g).toAdd * coeff χ h k)

theorem offset_boundary (he : Central e) (hχ : OddEndpoint.Closed χ) (g h k l : B) :
    Additive.ofMul (OddEndpoint.correction t χ g h k l) -
    Additive.ofMul (OddEndpoint.correction s χ g h k l) =
    d₃ Density.trivial (offsetCup s t χ) g h k l := by
  have heq : coeff (omega t) g h + (offset s t (g*h)).toAdd =
      coeff (omega s) g h + ((offset s t g).toAdd + (offset s t h).toAdd) :=
    congrArg Multiplicative.toAdd (offset_law s t he g h)
  have hx := coeff_law hχ h k l
  rw [← sign_class t,← sign_class s,d₃]
  simp only [Density.trivial,end_id,offsetCup,← map_sub,← map_add]
  apply congrArg sign
  rw [eq_sub_iff_add_eq.mpr heq,
    show coeff χ (h*k) l = coeff χ k l + coeff χ h (k*l) - coeff χ h k from
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hx)]
  ring

theorem InImage.relift {s : Section e} (he : Central e) {k : B → B → B → B → Angle}
    (h : InImage s k) : InImage t k := by
  obtain ⟨χ,hχ,u,hu⟩ := h
  refine ⟨χ,hχ,fun a b c ↦ u a b c - offsetCup s t χ a b c,fun g h i j ↦ ?_⟩
  rw [d₃_sub,← hu,← offset_boundary s t he hχ]
  abel

theorem image_section_independent (he : Central e) (k : B → B → B → B → Angle) :
    InImage s k ↔ InImage t k :=
  ⟨fun h ↦ h.relift t he, fun h ↦ h.relift s he⟩

end Onsiteability
