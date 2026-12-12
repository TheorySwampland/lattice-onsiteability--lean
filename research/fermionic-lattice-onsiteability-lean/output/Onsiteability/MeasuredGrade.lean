import Onsiteability.GradeTest

/-!
# From a cap test on the actual interval to vanishing of the strong three-class

This is a conditional bridge. The premise concerns individual homogeneous
columns of the disk and interval operators. The associator degree is derived.
-/

noncomputable section
namespace Onsiteability
open Density Density.Texture Plaquette

variable {G B L : Type} [Group G] [Group B] [MulAction B L]
  {e : Extension G B} {s : Section e} {f : Family G}
  {v a b : B → Bits L} {c : B → B → Bits L}

def IntervalChoice.GradedColumns (t : IntervalChoice B) (u : Restriction B) (D : Disk)
    (r : ℕ) (I : Arc) (f : Cell) (d : ℕ) (c : B → B → Bits L) : Prop :=
  let R := u.cut.capRegion D r f I.start
  ∃ (F : Mask) (l h : ℤ) (S : Finset Point), Column F l h ∧ l ≤ h ∧ lower l ∈ S ∧ upper h ∉ S ∧
  ∃ (T : Region) (J : Type) (_ : Fintype J) (p : Resolution T J) (x : J → Config L),
    (∀ g i, ∃ j z, x j = g⁻¹ • x i ∧ conjugate (u.disk g) (p.P j) = p.P i ∧
      ColumnGrade R (p.P j) (u.disk g) z) ∧
    (∀ g k i, conjugate (t.interval u D r I g k) (p.P i) = p.P i ∧
      ColumnGrade R (p.P i) (t.interval u D r I g k) (score F d S c g k (x i)))

theorem IntervalChoice.GradedColumns.measure {t : IntervalChoice B} {u : Restriction B}
    {D : Disk} {r d : ℕ} {I : Arc} {m : Cell}
    (h : t.GradedColumns u D r I m d c) (p : Degree.Lifts v a b c) (o : L) :
    t.HasDegree u D r I m (fun g j k ↦ Multiplicative.ofAdd (Degree.strong o c g j k)) := by
  obtain ⟨F,l,k,S,y,z,left,right,T,J,i,r,x,g,w⟩ := h
  exact degree_of_columns r x p o y z left right d g w

theorem Vanishing.measured_grade [Finite B] (z : Vanishing s f) (he : Central e)
    (h : Admissible e f) (p : Degree.Lifts v a b c) (o : L) (d : ℕ)
    (m : ∀ r₀ : ℕ, ∃ r ≥ r₀, ∀ N ≥ r, ∃ (D : Disk) (u : Restriction B) (I : Arc)
      (t : IntervalChoice B), D.Large N ∧ u.Agrees D r f s ∧ u.BoundaryValid D r f s ∧
        D.Long N I ∧ t.Factors u D r I f.cell ∧ t.GradedColumns u D r I f.cell d c) :
    Degree.StrongZero c := by
  obtain ⟨r₀,v⟩ := z.measurements he h
  obtain ⟨r,hr,t⟩ := m r₀
  obtain ⟨N,w,A⟩ := v r hr
  obtain ⟨D,u,I,t,hD,a,b,hI,k,y⟩ := t N w
  exact third_zero (D := u.disk) (C := t.interval u D r I) (R := u.cut.capRegion D r f.cell I.start)
    p o (A D hD u a b I hI t k).1 (y.measure p o)

end Onsiteability
