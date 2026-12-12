import Onsiteability.DoubleTrace

/-!
# Removing spatial factors on just one side of an overlap

Trace projection of a remote observable sees only the scalar coefficient
in the extra factor. Both algebras in the overlap may be proper subalgebras.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D A B : Algebra} {R S W : Region} {X Y P : Op}

theorem crossed_trace (s : S ≤ R) (w : W ≤ R) (sw : Disjoint S W)
    {Z : Op} (hz : Z ∈ localAlg S) (hy : Y ∈ localAlg W) (hx : X ∈ localAlg S) :
    normalizedTrace R (Z*Y*X) = normalizedTrace R (Z*X) * normalizedTrace R Y := by
  have z := localAlg_mono s hz
  have y := localAlg_mono w hy
  have x := localAlg_mono s hx
  rw [normalizedTrace_mul_comm (mul_mem z y) x,← mul_assoc,
    normalizedTrace_product s w sw (mul_mem hx hz) hy,
    ← normalizedTrace_restrict s (mul_mem hx hz),← normalizedTrace_restrict w hy,
    normalizedTrace_mul_comm x z]

theorem Projects.disjoint_extension (hp : Projects R C X P)
    (s : S ≤ R) (w : W ≤ R) (sw : Disjoint S W)
    (c : C ≤ localAlg S) (a : A ≤ localAlg W) (hc : Graded C) (ha : Graded A)
    (hx : X ∈ localAlg S) : Projects R (C ⊔ A) X P := by
  refine ⟨(show C ≤ C ⊔ A from le_sup_left) hp.1,fun Z hz ↦ ?_⟩
  have h : Z ∈ space C * space A := by
    rw [product_eq_sup (ordered a hc ha ((local_pair sw).mono c a))]
    exact hz
  refine Submodule.mul_induction_on h (fun Y hy T ht ↦ ?_) (fun U V hu hv ↦ ?_)
  · rw [crossed_trace s w sw (c hy) (a ht) (c hp.1),crossed_trace s w sw (c hy) (a ht) hx,
      hp.2 Y hy]
  · rw [add_mul,add_mul,normalizedTrace_add,normalizedTrace_add,hu,hv]

namespace DualBasis

variable {I J K T : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype T]
  (p : DualBasis R C I) (q : DualBasis R D J) (b : DualBasis R B K)

theorem drop_right (e : B = C ⊔ A) (s : S ≤ R) (w : W ≤ R) (sw : Disjoint S W)
    (c : C ≤ localAlg S) (d : D ≤ localAlg S) (a : A ≤ localAlg W)
    (hc : Graded C) (ha : Graded A) :
    q.overlap b = q.overlap p := by
  subst B
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have h := (p.projects _).disjoint_extension s w sw c a hc ha (d (q.left i))
  rw [(b.projects _).unique h b.ambient]

theorem drop_left (e : B = C ⊔ A) (s : S ≤ R) (w : W ≤ R) (sw : Disjoint S W)
    (c : C ≤ localAlg S) (d : D ≤ localAlg S) (a : A ≤ localAlg W)
    (hc : Graded C) (ha : Graded A) :
    b.overlap q = p.overlap q := by
  rw [b.swap,p.swap]
  exact drop_right p q b e s w sw c d a hc ha

def enlarge (h : R ≤ S) : DualBasis S C I where
  E := p.E
  F := p.F
  left := p.left
  right := p.right
  dual i j := (normalizedTrace_restrict h (mul_mem (p.r i) (p.l j))).trans (p.dual i j)
  size := p.size
  ambient := p.ambient.trans (localAlg_mono h)

theorem enlarge_overlap (h : R ≤ S) :
    (p.enlarge h).overlap (q.enlarge h) = p.overlap q := by
  rw [overlap_sum,overlap_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  exact congrArg₂ (· * ·) (normalizedTrace_restrict h (mul_mem (q.r j) (p.l i)))
    (normalizedTrace_restrict h (mul_mem (p.r i) (q.l j)))

end DualBasis
end Onsiteability.Cut
