import Onsiteability.Support
import Onsiteability.Restriction

/-!
# Removing the common physical core

A finite even unitary supported in R ∪ S which fixes the entire algebra
on S belongs to R. This uses every odd generator. It applies even if the
two disk restrictions have different cutoffs or different devices.
-/

noncomputable section
namespace Onsiteability

theorem LocalEven.trim {R S T : Region} {u : U} (hu : LocalEven T u) (hr : T ≤ R ⊔ S)
    (hf : ∀ X ∈ localAlg S, conjugate u X = X) : LocalEven R u := by
  apply Supported.localEven
  refine ⟨⟨T,hu⟩,fun K hk X hX ↦ ?_⟩
  let E := StarAlgHom.equalizer (conjugate u).toStarAlgHom
    (StarAlgEquiv.refl ℂ Op).toStarAlgHom
  have hsub : localAlg K ≤ E := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,a,b,rfl⟩)
    · change conjugate u (create x) = create x
      by_cases h : x ∈ T.1
      · exact hf _ (create_mem ((Finset.mem_union.mp (hr.1 h)).resolve_left
          (Finset.disjoint_right.mp hk.1 hx)))
      · exact hu.fixes (S := ({x},∅)) (by simp [Separate,h]) (create_mem (by simp))
    · change conjugate u (spin x a b) = spin x a b
      by_cases h : x ∈ T.2
      · exact hf _ (spin_mem ((Finset.mem_union.mp (hr.2 h)).resolve_left
          (Finset.disjoint_right.mp hk.2 hx)) a b)
      · exact hu.fixes (S := (∅,{x})) (by simp [Separate,h]) (spin_mem (by simp) _ _)
  exact hsub hX

theorem LocalEven.inf {R S : Region} {u : U} (h : LocalEven R u) (k : LocalEven S u) :
    LocalEven (R ⊓ S) u := by
  have he : R ≤ (R ⊓ S) ⊔ (R \ S) := by
    constructor <;> intro x hx <;> simp <;> grind
  exact h.trim he (fun _ hX ↦ k.fixes ⟨Finset.disjoint_right.mpr fun _ hx ↦
    (Finset.mem_sdiff.mp hx).2,Finset.disjoint_right.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2⟩ hX)

namespace Cut

/-- Actual registers of the internal collar. -/
def rim (d : Cut) (D : Disk) (r : ℕ) (c : Cell) : Region :=
  (d.belt D r).sup (d.net D r c)

theorem cover {d : Cut} {D : Disk} {r : ℕ} (hd : d.Valid D r) (c : Cell) :
    d.inside.sup (d.net D r c) ≤ d.rim D r c ⊔ (D.core r).sup c.net := by
  apply Finset.sup_le
  intro i hi
  by_cases h : i ∈ D.core r
  · have hn : i ∉ d.belt D r :=
      fun hm ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).2).2 h
    rw [net,ite_eq_right hn,sup_bot_eq]
    exact le_sup_of_le_right (Finset.le_sup h)
  · have hb : i ∈ d.belt D r :=
      Finset.mem_inter.mpr ⟨hi,Finset.mem_sdiff.mpr ⟨hd.2.1 hi,h⟩⟩
    exact le_sup_of_le_left (Finset.le_sup hb)

end Cut

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {a b : Restriction B} {F : Family G} {D : Disk} {r : ℕ}

/-- Input-side quotient for any two choices on the same geometric disk.
The two collars can have different local algebras. -/
theorem Restriction.Agrees.quotient (ha : a.Agrees D r F s) (hb : b.Agrees D r F s)
    (g : B) : LocalEven (a.cut.rim D r F.cell ⊔ b.cut.rim D r F.cell)
      ((a.disk g)⁻¹ * b.disk g) := by
  let K := (D.core r).sup F.cell.net
  let R := a.cut.rim D r F.cell ⊔ b.cut.rim D r F.cell
  have hu : LocalEven (R ⊔ K) (a.disk g) :=
    (ha.2 g).1.1.localEven.mono ((Cut.cover ha.1 F.cell).trans (sup_le_sup le_sup_left le_rfl))
  have hv : LocalEven (R ⊔ K) (b.disk g) :=
    (hb.2 g).1.1.localEven.mono ((Cut.cover hb.1 F.cell).trans (sup_le_sup le_sup_right le_rfl))
  apply (hu.inv.mul hv).trim (S := K) le_rfl
  intro X hX
  have he := PlaneValue.unique ((ha.2 g).2 X hX) ((hb.2 g).2 X hX)
  rw [conjugate_mul,← he,← conjugate_mul,inv_mul_cancel,conjugate_one]

end Onsiteability
