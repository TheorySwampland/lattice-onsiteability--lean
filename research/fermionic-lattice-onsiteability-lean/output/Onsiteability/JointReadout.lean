import Onsiteability.ReferenceTensor

/-!
# A simultaneous readout for finitely many separated label registers

The output retains all projections needed to distinguish labels. In the
reverse direction any column selected by a particular family of local
projections belongs to a corresponding joint sector. No rank assumptions
or dimension counting are necessary.
-/

noncomputable section
namespace Onsiteability

namespace Resolution

variable {R S T : Region} {I J : Type} [Fintype I] [Fintype J]
  (p : Resolution R I) (q : Resolution S J)

def promote (h : R ≤ T) : Resolution T I :=
  {p with mem := fun i ↦ localAlg_mono h (p.mem i)}

theorem commute (hd : Disjoint R S) (i : I) (j : J) : Commute (p.P i) (q.P j) :=
  commute_external (Prod.disjoint_iff.mp hd) (p.mem _) (p.even _) (q.mem _)

def joint (hd : Disjoint R S) : Resolution (R ⊔ S) (I × J) where
  P k := p.P k.1 * q.P k.2
  mem _ := mul_mem (localAlg_mono le_sup_left (p.mem _)) (localAlg_mono le_sup_right (q.mem _))
  even k := by rw [IsEven,map_mul,show grade (p.P _) = _ from p.even k.1,
                     show grade (q.P _) = _ from q.even k.2]
  adj k := by rw [star_mul,p.adj,q.adj,(p.commute q hd _ _).eq]
  idem k := by rw [op_interchange (p.commute q hd _ _).symm,p.idem,q.idem]
  orthogonal i j hh := by
    rw [op_interchange (p.commute q hd _ _).symm]
    by_cases h : i.1 = j.1
    · rw [q.orthogonal _ _ (fun e ↦ hh (Prod.ext h e)),mul_zero]
    · rw [p.orthogonal _ _ h,zero_mul]
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,q.total,mul_one,p.total]

def trivial : Resolution ⊥ Unit where
  P _ := 1
  mem _ := one_mem _
  even _ := map_one grade
  adj _ := star_one _
  idem _ := one_mul _
  orthogonal i j h := False.elim (h (Subsingleton.elim ..))
  total := by simp

end Resolution

variable {B : Type} [Fintype B] [Nonempty B] {n : Site → Region}
  (p : ∀ i, Resolution (n i) B) (A : Finset Site)

/-- Joint finite resolution of the labels in A, with an explicit test
and a simultaneous sector selection lemma. -/
theorem joint_readout (hs : Separated n) :
    ∃ (J : Type) (_ : Fintype J) (q : Resolution (A.sup n) J) (read : J → Site → B),
      (∀ j i, i ∈ A → (p i).P (read j i) * q.P j = q.P j) ∧
      (∀ (b : Site → B) (X : Op), (∀ i ∈ A, (p i).P (b i) * X = X) →
        ∃ j, (∀ i ∈ A, read j i = b i) ∧ q.P j * X = X) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,Resolution.trivial,fun _ _ ↦ Classical.arbitrary B,
      by simp,fun _ _ _ ↦ ⟨(),by simp,one_mul _⟩⟩
  | @insert i A hi ih =>
    obtain ⟨J,inst,q,read,hq,hh⟩ := ih
    have hd : Disjoint (n i) (A.sup n) := Finset.disjoint_sup_right.mpr
      fun j hj ↦ hs _ _ (fun e ↦ hi (e.symm ▸ hj))
    rw [Finset.sup_insert]
    let read' : B × J → Site → B := fun z k ↦ if k = i then z.1 else read z.2 k
    refine ⟨B × J,inferInstance,(p i).joint q hd,read',fun j k hk ↦ ?_,fun b X hX ↦ ?_⟩
    · change (p k).P (read' j k) * ((p i).P j.1 * q.P j.2) = _
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp only [read',ite_eq_left rfl,← mul_assoc,(p k).idem,Resolution.joint]
      · have hn : k ≠ i := fun e ↦ hi (e ▸ hk)
        rw [show read' j k = read j.2 k from ite_eq_right hn,← mul_assoc,
          ((p k).commute (p i) (hs _ _ hn) _ _).eq,mul_assoc,hq _ _ hk]
        rfl
    · obtain ⟨j,hj,he⟩ := hh b X (fun k hk ↦ hX k (Finset.mem_insert_of_mem hk))
      refine ⟨(b i,j),fun k hk ↦ ?_,?_⟩
      · by_cases hk' : k = i
        · simp [read',hk']
        · exact (show read' (b i,j) k = read j k from ite_eq_right hk').trans
            (hj _ ((Finset.mem_insert.mp hk).resolve_left hk'))
      · change (p i).P (b i) * q.P j * X = X
        rw [mul_assoc,he,hX i (Finset.mem_insert_self ..)]

end Onsiteability
