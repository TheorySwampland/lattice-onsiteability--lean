import Onsiteability.Diagonal
import Onsiteability.SectorRotation

/-!
# A local choice of unitaries controlled by an even readout

The readout projections may be global. We ask that different operations
are distinguishable by a local even test, and that the operations preserve
the labels. The commutant calculation then localizes the spectral sum.
-/

noncomputable section
namespace Onsiteability.Resolution
open SignWord

variable {R S : Region} {I : Type} [Fintype I] (p : Resolution R I) (u : I → U)

def preserves : Prop := ∀ i j, Commute (u i).val (p.P j)

def distinguishes (S : Region) : Prop :=
  ∀ i j, u i ≠ u j → ∃ Z ∈ localAlg S, IsEven Z ∧ p.P i * Z = p.P i ∧ Z * p.P j = 0

def selection : Op := ∑ i, (u i).val * p.P i

theorem selection_right (i : I) : p.selection u * p.P i = (u i).val * p.P i := by
  classical
  rw [selection,Finset.sum_mul,Finset.sum_eq_single i,mul_assoc,p.idem]
  · exact fun j _ hj ↦ by rw [mul_assoc,p.orthogonal _ _ hj,mul_zero]
  · simp

variable {p u} (h : p.preserves u)
include h

theorem selection_left (i : I) : p.P i * p.selection u = (u i).val * p.P i := by
  classical
  rw [selection,Finset.mul_sum,Finset.sum_eq_single i,← mul_assoc,(h i i).symm.eq,
    mul_assoc,p.idem]
  · intro j _ hj
    rw [← mul_assoc,(h j i).symm.eq,mul_assoc,p.orthogonal _ _ (Ne.symm hj),mul_zero]
  · simp

theorem selection_star_right (i : I) :
    star (p.selection u) * p.P i = p.P i * star (u i).val := by
  have he := congrArg star (selection_left h i)
  simpa only [star_mul,p.adj] using he

theorem selection_unitary : p.selection u ∈ unitary Op := by
  rw [Unitary.mem_iff]
  constructor
  · apply p.ext_right
    intro i
    rw [mul_assoc,selection_right,(h i i).eq,← mul_assoc,selection_star_right h,
      mul_assoc,(u i).property.1,mul_one,one_mul]
  · apply p.ext_right
    intro i
    rw [mul_assoc,selection_star_right h,← mul_assoc,selection_right,(h i i).eq,
      mul_assoc,(u i).property.2,mul_one,one_mul]

def select (h : p.preserves u) : U := ⟨_,selection_unitary h⟩

theorem select_right (i : I) : OnColumn (p.P i) (select h) (u i) :=
  p.selection_right u i

theorem select_commutes (i : I) : Commute (select h).val (p.P i) :=
  (p.selection_right u i).trans (selection_left h i).symm

theorem select_local (hu : ∀ i, LocalEven S (u i)) (hd : p.distinguishes u S) :
    LocalEven S (select h) := by
  apply Supported.localEven
  refine ⟨⟨R ⊔ S,?_,?_⟩,fun T hs X hx ↦ ?_⟩
  · exact sum_mem fun i _ ↦ mul_mem ((hu i).mono le_sup_right).1 (localAlg_mono le_sup_left (p.mem i))
  · change grade (p.selection u) = p.selection u
    rw [selection,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul,show grade (u i).val = _ from (hu i).2,show grade (p.P i) = _ from p.even i]
  · have hc : (select h).val * X = X * (select h).val := by
      apply p.ext_blocks
      intro i j
      change p.P i * (p.selection u * X) * p.P j = p.P i * (X * p.selection u) * p.P j
      rw [← mul_assoc,selection_left h,mul_assoc (p.P i) (X * _),mul_assoc X,
        selection_right,← mul_assoc X,(commute_external hs (hu j).1 (hu j).2 hx).symm.eq,
        mul_assoc (u j).val,← mul_assoc (p.P i) (u j).val,(h j i).symm.eq]
      simp only [mul_assoc]
      by_cases he : u i = u j
      · rw [he]
      · obtain ⟨Z,hz,hZ,hi,hj⟩ := hd i j he
        have he0 : p.P i * (X * p.P j) = 0 := by
          calc
            _ = p.P i * Z * (X * p.P j) := by rw [hi]
            _ = 0 := by
              rw [mul_assoc,← mul_assoc Z,(commute_external hs hz hZ hx).eq,
                mul_assoc X,hj,mul_zero,mul_zero]
        rw [he0,mul_zero,mul_zero]
    rw [conjugate_apply,hc,mul_assoc,(select h).property.2,mul_one]

end Onsiteability.Resolution
