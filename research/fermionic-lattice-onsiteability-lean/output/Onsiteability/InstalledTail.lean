import Onsiteability.ResetDensity

/-! # Fixing the same labelled regular copy before taking a vertex lift -/

noncomputable section
namespace Onsiteability
open Face Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable [Fintype B] {H : Setup S q b C M} {α : VertexPhase B}

def Face.Setup.InstalledTail (H : Setup S q b C M) (α : VertexPhase B) : Prop :=
  RegularCopy e q ∧ HasColumns s q ∧ 0 < D ∧ gridWidth r k j ≤ b ∧
  vertexSize b r j m ≤ n ∧ H.Law α ∧
    ∀ N ≥ M, ∃ L : Setup S q b C N, L.Uses H.rule α

def LabelledGrid (s : Section e) (f : Family G) : Prop :=
  ∃ (q : Site → G →* U) (D j r k m b n : ℕ) (pn : 0 < n)
    (v R : Site → G →* U) (X : G → U) (M : ℕ) (S : Mesh s f D j r k m pn v R X M)
    (C : EdgeRule B) (H : Setup S q b C M) (α : VertexPhase B), H.InstalledTail α

theorem UniformEdge.labelled (h : UniformEdge s f) (he : Central e) : LabelledGrid s f := by
  obtain ⟨q,hq,w⟩ := regular_columns s he
  obtain ⟨D,j,r,k,m,J,hD,t⟩ := h
  let b := gridWidth r k j
  obtain ⟨n,pn,size,u⟩ := compatible_large f.cell.positive (max J (vertexSize b r j m))
  obtain ⟨v,R,X,M,S,C,_,_,i,z⟩ := t b le_rfl n size pn (dvd_mul_of_dvd_right u _)
  obtain ⟨H⟩ := i.setup hq
  have l := (max_le_iff.mp size).2
  obtain ⟨α,a,_⟩ := H.multiplier (show gridWidth r k j ≤ b from le_rfl) l
  refine ⟨q,D,j,r,k,m,b,n,pn,v,R,X,M,S,C,H,α,hq,w,hD,le_rfl,l,a,fun N hN ↦ ?_⟩
  obtain ⟨T,_,i⟩ := z N hN
  obtain ⟨L⟩ := i.setup hq
  exact ⟨L,H.uses_rule L hq le_rfl l a⟩

theorem Vanishing.labelled_grid [Finite G] (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    LabelledGrid s f := (z.uniform_edge he h).labelled he

namespace Face.Setup.InstalledTail
variable (p : H.InstalledTail α)
include p

theorem descent : Face.Descent H.rule :=
  vertex_descent (H.degree_laws p.2.2.2.2.2.1 p.2.2.2.2.2.2)

theorem extraction :
    let d := Nat.card B
    let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
    H.Extraction α d :=
  H.extraction α p.descent p.2.2.2.2.1 p.2.2.2.2.2.2 _ rfl

theorem primitive {x y : B → Bits B} {c : B → B → Bits B}
    (h : Density.Degree.Lifts (inputBits H.rule) x y c) (z : Density.Degree.StrongZero c) :
    ∃ u t, Erases H.rule (Nat.card B) u t := by
  let _ : NeZero (Nat.card B) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  obtain ⟨u,t,w,_⟩ := H.scalar_step α p.2.2.2.2.1 p.2.2.2.2.2.2 (Nat.card B) rfl x y c h z
  exact ⟨u,t,w⟩

end Face.Setup.InstalledTail
end Onsiteability
