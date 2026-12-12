import Onsiteability.EdgePrototype

/-!
# Uniform edge rule on the complete compatible tail

The temporary home grid is one of the allowed grids. Every target
uses translations of the same finite list of gates for each pair.
-/

noncomputable section
namespace Onsiteability
open Face Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

def Face.Mesh.Installed (S : Mesh s f D j r k m pn v R X M) (b : ℕ) (C : EdgeRule B)
    (T : Mesh s f D j r k m pn v R X N) (W : Grid N → U) : Prop :=
  (∀ i, Window f D B n M i (W i)) ∧
  S.Prototype b C ∧
  OpenGates s f.cell D n b (radius r j m) T.A T.T T.Y T.P (install n W C)

theorem Face.Mesh.install_at (S : Mesh s f D j r k m pn v R X M) (T : Mesh s f D j r k m pn v R X N)
    {C : EdgeRule B} (hC : S.Prototype b C) (size : vertexSize b r j m ≤ n)
    (h : ∀ i : Grid N, ∀ w, FullShift f.cell D B n i w → Window f D B n M i w) :
    ∃ W, S.Installed b C T W := by
  choose W hw using full_shift pn T.positive f.cell D B
  have a (i) := h i _ (hw i)
  exact ⟨W,a,hC,S.install_open T hC size a⟩

def UniformEdge (s : Section e) (f : Family G) : Prop :=
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (vertexSize b r j m), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ)
      (S : Mesh s f D j r k m pn v R X a) (C : EdgeRule B) (W : Grid a → U),
      S.Prototype b C ∧ S.Installed b C S W ∧
      ∀ N ≥ a, ∃ (T : Mesh s f D j r k m pn v R X N) (W' : Grid N → U), S.Installed b C T W'

variable [Finite G] [Finite B]

theorem GridTable.uniform_edge (h : GridTable s f) (adm : Admissible e f) :
    UniformEdge s f := by
  obtain ⟨D,j,r,k,m,J,d,t⟩ := h
  refine ⟨D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨u,l⟩ := max_le_iff.mp hn
  obtain ⟨v,R,X,a,y⟩ := t n u pn sub
  obtain ⟨c,w⟩ := adm.window D pn sub
  let A := max 6 (max a c)
  have build (M : ℕ) (hm : A ≤ M) : Nonempty (Mesh s f D j r k m pn v R X M) := by
    obtain ⟨p,b⟩ := max_le_iff.mp hm
    obtain ⟨W,v',R',F,T,P,o,z,q,i,g⟩ := y M (max_le_iff.mp b).1 (by omega)
    exact ⟨⟨p,sub,W,v',R',F,T,P,o,z,q,i,g⟩⟩
  obtain ⟨S⟩ := build A le_rfl
  obtain ⟨C,t⟩ := S.prototype hb l
  have low : c ≤ A := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨W,p⟩ := S.install_at S t l (w A low A low)
  refine ⟨v,R,X,A,S,C,W,t,p,fun N hN ↦ ?_⟩
  obtain ⟨T⟩ := build N hN
  exact ⟨T,S.install_at T t l (w A low N (low.trans hN))⟩

theorem Admissible.uniform_edge (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : UniformEdge s f :=
  (((h.face_table he input).tiled_table h).grid_table s).uniform_edge h

theorem Vanishing.uniform_edge (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    UniformEdge s f := (z.grid_table he h).uniform_edge h

end Onsiteability
