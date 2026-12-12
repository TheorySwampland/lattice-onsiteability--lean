import Onsiteability.Restriction

/-!
# Atlas 96. Completeness of fermionic lattice onsiteability obstructions

Review candidate for the periodic exact-unitary statement at Comparator 72201c4.
There is no placeholder proof. Both directions use the same extension and family.
-/

namespace Onsiteability

/-- Sufficiency, the main implication of the specified conjecture. -/
def Sufficiency : Prop :=
  ∀ (G B : Type) [Group G] [Group B] [Finite G] [Finite B]
    (e : Extension G B) (_ : Central e) (s : Section e) (F : Family G),
      Admissible e F → Vanishing s F → StablyOnsite e F

/-- Necessity under exactly the same stabilization and quantifiers. -/
def Necessity : Prop :=
  ∀ (G B : Type) [Group G] [Group B] [Finite G] [Finite B]
    (e : Extension G B) (_ : Central e) (s : Section e) (F : Family G),
      Admissible e F → StablyOnsite e F → Vanishing s F

/-- The full equivalence, for arbitrary normalized section. -/
def Atlas96 : Prop :=
  ∀ (G B : Type) [Group G] [Group B] [Finite G] [Finite B]
    (e : Extension G B) (_ : Central e) (s : Section e) (F : Family G),
      Admissible e F → (Vanishing s F ↔ StablyOnsite e F)

theorem split_target : Atlas96 ↔ Sufficiency ∧ Necessity :=
  ⟨fun h ↦ ⟨fun G B _ _ _ _ e he s F hf ↦ (h G B e he s F hf).mp,
    fun G B _ _ _ _ e he s F hf ↦ (h G B e he s F hf).mpr⟩,
   fun h G B _ _ _ _ e he s F hf ↦ ⟨h.1 G B e he s F hf, h.2 G B e he s F hf⟩⟩

end Onsiteability
