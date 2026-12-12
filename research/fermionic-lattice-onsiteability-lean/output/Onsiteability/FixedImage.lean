import Onsiteability.Equip
import Onsiteability.ImageOnsite
import Onsiteability.FullScalar

/-!
# Exact scalar sufficiency with no mode or free-label assumptions

A fixed periodic scalar input may have degenerate or missing sectors.
After two spatial lifts, membership in the image of T_ω suffices. All
additional modes and their true onsite actions are supplied in the proof.
-/

noncomputable section
namespace Onsiteability
open Density

variable {G B L : Type} [Group G] [Group B] [Finite B] [MulAction B L]
  {e : Extension G B} (s : Section e) {F : Family G} {a : B → Density.Rule L Angle}

/-- The circle-valued image test uses the cochain from the same section
as the actual regular-register Majorana calculation. -/
def InImage (s : Section e) (k : B → B → B → B → Angle) : Prop :=
  ∃ χ : B → B → Bit, OddEndpoint.Closed χ ∧ ∃ u : B → B → B → Angle,
    ∀ g h i j, k g h i j - Additive.ofMul (OddEndpoint.correction s χ g h i j) =
      d₃ trivial u g h i j

theorem fixed_image_sufficient (he : Central e) (hF : Admissible e F)
    (hs : FixedScalar e F a) (o : L)
    {z : B → Angle} {a₁ a₂ : B → B → Density.Rule L Angle}
    {c : B → B → B → Density.Rule L Angle} (hl : Lifts (recenter a z) a₁ a₂ c)
    (hm : InImage s (strong o c)) : StablyOnsite e F := by
  classical
  let _ := Fintype.ofFinite B
  rcases subsingleton_or_nontrivial B with ht | ht
  · have hz : StrongZero c := by
      apply (hl.strongZero_iff o).mpr
      refine ⟨fun _ _ _ ↦ strong o c 1 1 1 1,fun g h i j ↦ ?_⟩
      rw [Subsingleton.elim g 1,Subsingleton.elim h 1,Subsingleton.elim i 1,Subsingleton.elim j 1]
      simp [d₃,Density.trivial,end_id]
    exact fixed_scalar_sufficient hF (hs.recenter z) (fun _ ↦ 1) (fun _ _ ↦ Subsingleton.elim ..) hl hz
  · have hn : 1 < Nat.card B := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr ht
    have hp (g : B) (u : L × B) : (g • u).1 = g • u.1 := rfl
    obtain ⟨χ,hχ,u,hu⟩ := hm
    refine Texture.image_sufficient he hF (Pack.equip s he hn hF hs) (fun _ _ ↦ rfl) hχ
      (o,1) (hl.letters_map Prod.fst hp) ⟨u,fun g h i j ↦ ?_⟩
    rw [strong_letters Prod.fst hp]
    exact hu g h i j

/-- In the full-readout case the lifts are produced by the exact physical
group law. Only evaluation of the extracted class remains. -/
theorem full_image_sufficient (he : Central e) (hF : Admissible e F)
    (hs : FullScalar e F a) (o : L)
    (hm : ∀ z a₁ a₂ c, Lifts (recenter a z) a₁ a₂ c → InImage s (strong o c)) :
    StablyOnsite e F := by
  obtain ⟨z,a₁,a₂,c,hl⟩ := (hs.laws hF).lifts o
  exact fixed_image_sufficient s he hF hs.fixed o hl (hm _ _ _ _ hl)

end Onsiteability
