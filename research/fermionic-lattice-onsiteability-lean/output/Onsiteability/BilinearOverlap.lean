import Onsiteability.TwistedAverage

/-!
# Overlap from arbitrary trace-dual bases

The formula is bilinear, with the adjoints supplied by the dual basis in
the orthonormal special case. The projections are the unique trace-pairing
projections. They are defined on the same ambient operator space.
-/

noncomputable section
namespace Onsiteability.Cut.DualBasis

variable {R : Region} {C D : Algebra} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  (p : DualBasis R C I) (q : DualBasis R D J)

def proj (X : Op) : Op := ∑ i, normalizedTrace R (p.F i * X) • p.E i

theorem projects (X : Op) : Projects R C X (p.proj X) := by
  refine ⟨sum_mem (fun i _ ↦ C.smul_mem (p.left i) _),fun Z hz ↦ ?_⟩
  conv_rhs => rw [← p.expand_right hz]
  rw [proj,Finset.mul_sum,Finset.sum_mul,normalizedTrace_sum,normalizedTrace_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [mul_smul_comm,smul_mul_assoc,normalizedTrace_smul,normalizedTrace_smul,mul_comm]

theorem proj_mem (X : Op) : p.proj X ∈ localAlg R := p.ambient (p.projects X).1

theorem proj_swap {X Y : Op} (hy : Y ∈ localAlg R) :
    normalizedTrace R (Y * p.proj X) = normalizedTrace R (p.proj Y * X) := by
  rw [← (p.projects X).2 _ (p.projects Y).1,
    normalizedTrace_mul_comm hy (p.proj_mem X),
    normalizedTrace_mul_comm (p.proj_mem Y) (p.proj_mem X),
    (p.projects Y).2 _ (p.projects X).1]

theorem proj_smul (z : ℂ) (X : Op) : p.proj (z • X) = z • p.proj X := by
  simp only [proj,mul_smul_comm,normalizedTrace_smul,mul_smul,Finset.smul_sum]

def overlap : ℂ := ∑ i, normalizedTrace R (p.F i * q.proj (p.E i))

theorem overlap_sum : p.overlap q =
    ∑ i, ∑ j, normalizedTrace R (q.F j * p.E i) * normalizedTrace R (p.F i * q.E j) := by
  simp only [overlap,proj,Finset.mul_sum,normalizedTrace_sum,mul_smul_comm,normalizedTrace_smul]

theorem swap : p.overlap q = q.overlap p := by
  rw [overlap_sum,overlap_sum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem change_right (q' : DualBasis R D T) : p.overlap q = p.overlap q' :=
  Finset.sum_congr rfl fun i _ ↦ congrArg (fun Z ↦ normalizedTrace R (p.F i * Z))
    ((q.projects _).unique (q'.projects _) q.ambient)

theorem change_left (p' : DualBasis R C T) : p.overlap q = p'.overlap q := by
  rw [p.swap,q.change_right p p',q.swap]

theorem twisted_projection (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) {X : Op} (hx : X ∈ localAlg R) :
    twist R (p.avg X) = (Module.finrank ℂ C : ℂ) • q.proj (twist R X) := by
  rw [← q.proj_smul]
  exact (p.avg_projects h hc hd hs hx).unique (q.projects _) q.ambient

theorem avg_eq (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) {X : Op} (hx : X ∈ localAlg R) :
    p.avg X = (Module.finrank ℂ C : ℂ) • twist R (q.proj (twist R X)) := by
  rw [← twist_twice (p.avg_mem hx),p.twisted_projection q h hc hd hs hx,twist_smul]

end Onsiteability.Cut.DualBasis
