import Onsiteability.LiftedScalar

/-! # Two independent physical measurements using one global vanishing hypothesis -/

section Grade
noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}
variable {A : Finset Site} {n m : Site → Region} {j k r : ℕ} {w : U}
variable {f : Family G} {D : Disk} {b : Cut} {C : B → B → Circuit}
variable {I : Arc} {i : IntervalChoice B} {u : Restriction B}
open Density Density.Texture Plaquette
variable {L : Type} [MulAction B L] {d : ℕ}
  {v a t : B → Bits L} {c : B → B → Bits L}

def Plaquette.GradeRead (Y : B → U) (C : B → B → U) (R : Region)
    (d : ℕ) (c : B → B → Bits L) : Prop :=
  ∃ (F : Mask) (l h : ℤ) (S : Finset Point), Column F l h ∧ l ≤ h ∧ lower l ∈ S ∧ upper h ∉ S ∧
  ∃ (T : Region) (J : Type) (_ : Fintype J) (p : Resolution T J) (x : J → Config L),
    (∀ g i, ∃ j z, x j = g⁻¹ • x i ∧ conjugate (Y g) (p.P j) = p.P i ∧
      ColumnGrade R (p.P j) (Y g) z) ∧
    (∀ g k i, conjugate (C g k) (p.P i) = p.P i ∧
      ColumnGrade R (p.P i) (C g k) (score F d S c g k (x i)))

theorem Plaquette.GradeRead.degree {C : B → B → U} (y : GradeRead Y C R d c) (p : Degree.Lifts v a t c) (o : L)
    (g h k : B) :
    EndDegree R (gamma Y C g h k) (Multiplicative.ofAdd (Degree.strong o c g h k)) := by
  obtain ⟨F,l,j,S,hl,hj,m,n,J,B',_,P,x,u,i⟩ := y
  exact degree_of_columns P x p o hl hj m n d u i g h k

def GradeDisks (s : Section e) (f : Family G) (d : ℕ) (c : B → B → Bits L) :=
  CofinalTest s f fun i u D r I ↦
    ∃ (T : Region) (Z : G →* U) (w : U) (R S : Region),
      Disjoint (u.cut.inside.sup (u.cut.net D r f.cell)) T ∧ Onsite e T Z ∧
      Cut.Preserves w ∧ Disjoint R S ∧ Carries w (u.cut.capRegion D r f.cell I.start) R ∧
      Carries w (u.cut.capRegion D r f.cell (I.start+I.length)) S ∧
      GradeRead (raisedLift s w u.disk Z) (pairIn w (i.interval u D r I)) R d c

theorem Vanishing.raised_grade [Finite B] (z : Vanishing s f) (he : Central e)
    (h : Admissible e f) (p : Degree.Lifts v a t c) (o : L) (m : GradeDisks s f d c) :
    Degree.StrongZero c := by
  obtain ⟨r₀,v⟩ := z.measurements he h
  obtain ⟨r,hr,t⟩ := m r₀
  obtain ⟨N,w,A⟩ := v r hr
  obtain ⟨D,u,I,i,hD,a,b,hI,k,test⟩ := t N w
  obtain ⟨T,Z,w',R,S,y,q,e,s',m,l,v⟩ := test
  obtain ⟨ρ,dg⟩ := (A D hD u a b I hI i k).1
  exact third_zero (D := raisedLift s w' u.disk Z) (C := pairIn w' (i.interval u D r I))
    (R := R) p o ⟨ρ,dg.raised he (hD.lower w) (hI.lower w) a b k y q e s' m l⟩
      (v.degree p o)

end Onsiteability
end
end Grade

section Scalar
noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}
variable {A : Finset Site} {n m : Site → Region} {j k r : ℕ} {w : U}
variable {f : Family G} {D : Disk} {b : Cut} {C : B → B → Circuit}
variable {I : Arc} {i : IntervalChoice B} {u : Restriction B}
open Density Density.Texture Plaquette
variable {L : Type} [MulAction B L] {d : ℕ}
  {v : B → Density.Rule L Angle} {a a' t t' : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle}

def ScalarDisks (s : Section e) (f : Family G) (d : ℕ) (a t : B → B → Density.Rule L Angle)
    (c : B → B → B → Density.Rule L Angle) :=
  CofinalTest s f fun i u D r I ↦
    ∃ (T : Region) (Z : G →* U) (w : U),
      Disjoint (u.cut.inside.sup (u.cut.net D r f.cell)) T ∧ Onsite e T Z ∧
      (∀ g h k, LocalEven (u.cut.endRegion D r f.cell I.start) (i.gammaL g h k) ∧
        LocalEven (u.cut.endRegion D r f.cell (I.start+I.length)) (i.gammaR g h k)) ∧
      ScalarRead (raisedLift s w u.disk Z) (pairIn w (i.interval u D r I))
        (pairIn w i.leftPart) (tripleIn w i.gammaL) (tripleIn w i.gammaR) d a t c

theorem Vanishing.raised_scalar [Finite B] (z : Vanishing s f) (he : Central e)
    (h : Admissible e f) (b : Density.BlockLift d v a t c) (l : Lifts v a' t' c) (o : L)
    (m : ScalarDisks s f d a t c) : InImage s (strong o c) := by
  obtain ⟨r₀,y⟩ := z.measurements he h
  obtain ⟨r,hr,t⟩ := m r₀
  obtain ⟨N,w₀,A⟩ := y r hr
  obtain ⟨D,u,I,i,hD,a,hb,hI,k,T,Z,w,p,q,hj,hc⟩ := t N w₀
  obtain ⟨ev,_,eq⟩ := k.read_scalar a p q hj hc b l o
  exact InImage.of_negative_measurement eq ((A D hD u a hb I hI i k).2 ev)

end Onsiteability
end
end Scalar
