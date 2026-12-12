import Onsiteability.FullUnits

/-!
# A common index set for two finite matrix algebras

The entries are obtained from a common source column and a bijection on
the labels. They are even whenever the corresponding region has no modes.
-/

noncomputable section
namespace Onsiteability

open scoped Classical

structure Chart (R : Region) (I : Type) where
  index : I ≃ Label R

namespace Chart

variable {I : Type} {R S : Region} (c : Chart R I)

def E (i j : I) : Op :=
  FullUnits.entry R (fun _ ↦ false,fun _ ↦ 0) (c.index i) (c.index j)

theorem adj (i j : I) : star (c.E i j) = c.E j i := FullUnits.entry_star _ _ _ _

theorem mul [DecidableEq I] (i j k l : I) :
    c.E i j * c.E k l = if j = k then c.E i l else 0 := by
  simp only [E,FullUnits.entry_mul,c.index.injective.eq_iff]

theorem mem (i j : I) : c.E i j ∈ localAlg R := FullUnits.entry_mem _ _ _ _

theorem even (hr : R.1 = ∅) (i j : I) : IsEven (c.E i j) := by
  rw [IsEven,← regionParity_conjugate (c.mem i j),parity_bosonic hr,conjugate_one]

theorem comm (d : Chart S I) (hr : R.1 = ∅) (hd : Disjoint R S) (i j k l : I) :
    Commute (c.E i j) (d.E k l) :=
  commute_external (Prod.disjoint_iff.mp hd) (c.mem _ _) (c.even hr _ _) (d.mem _ _)

variable [Fintype I]

theorem total : ∑ i, c.E i i = 1 := by
  simp only [E,FullUnits.entry_diag]
  exact (c.index.sum_comp (fun a ↦ operatorUnit R a a)).trans (operatorUnit_total _)

theorem expand {X : Op} (hx : X ∈ localAlg R) :
    ∃ z : I → I → ℂ, X = ∑ i, ∑ j, z i j • c.E i j := by
  let o : Label R := (fun _ ↦ false,fun _ ↦ 0)
  obtain ⟨z,hz⟩ := FullUnits.entry_expand R o hx
  refine ⟨fun i j ↦ z (c.index i) (c.index j),?_⟩
  rw [hz]
  symm
  refine Eq.trans ?_ (c.index.sum_comp (fun a ↦ ∑ b, z a b • FullUnits.entry R o a b))
  exact Finset.sum_congr rfl (fun i _ ↦ c.index.sum_comp (fun b ↦
    z (c.index i) b • FullUnits.entry R o (c.index i) b))

end Chart
end Onsiteability
