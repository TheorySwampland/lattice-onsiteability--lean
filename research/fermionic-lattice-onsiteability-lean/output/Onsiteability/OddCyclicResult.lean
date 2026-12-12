import Onsiteability.ResetLocal
import Onsiteability.Necessity

/-!
# Atlas 96 for all finite odd cyclic quotients

The general extension need only be central. The forward construction
uses the first index condition alone. No scalar, translation or auxiliary
hypothesis is added to the exact periodic family.
-/

noncomputable section
namespace Onsiteability
open Face

variable {G B : Type} [Group G] [Group B] [Finite G] [IsCyclic B]
  {e : Extension G B} {s : Section e} {f : Family G}

theorem LabelledGrid.odd_cyclic [Fintype B] (y : LabelledGrid s f) (he : Central e)
    (adm : Admissible e f) (odd : Odd (Nat.card B)) : StablyOnsite e f := by
  obtain ⟨q,D,j,r,k,m,b,n,pn,v,R,X,M,S,C,H,α,p⟩ := y
  apply p.odd_cyclic adm he odd
  intro d i u t h
  exact p.reset_local adm h

variable [Finite B]

theorem UniformEdge.odd_cyclic (y : UniformEdge s f) (he : Central e)
    (adm : Admissible e f) (odd : Odd (Nat.card B)) : StablyOnsite e f := by
  let _ := Fintype.ofFinite B
  exact (y.labelled he).odd_cyclic he adm odd

theorem SquareTable.odd_cyclic (y : SquareTable s f) (he : Central e)
    (adm : Admissible e f) (odd : Odd (Nat.card B)) : StablyOnsite e f :=
  ((((y.face_table he adm).tiled_table adm).grid_table s).uniform_edge adm).odd_cyclic he adm odd

theorem odd_cyclic_square_iff (s : Section e) (he : Central e)
    (adm : Admissible e f) (odd : Odd (Nat.card B)) :
    SquareTable s f ↔ StablyOnsite e f :=
  ⟨fun y ↦ y.odd_cyclic he adm odd,
    fun t ↦ (necessity G B e he s f adm t).square_table he adm⟩

theorem odd_cyclic_index_iff (s : Section e) (he : Central e)
    (adm : Admissible e f) (odd : Odd (Nat.card B)) :
    (∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) ↔ StablyOnsite e f := by
  refine ⟨fun y ↦ (adm.uniform_edge he y).odd_cyclic he adm odd,fun t ↦ ?_⟩
  obtain ⟨r,_,w⟩ := necessity G B e he s f adm t
  refine ⟨r,fun D h ↦ ?_⟩
  obtain ⟨a,b,c,_⟩ := w D h
  refine ⟨a,b,fun g k ↦ ?_⟩
  obtain ⟨one,u,eq⟩ := c g k
  exact ⟨eq ▸ u.local_value,one⟩

/-- The original equivalence on the subclass. Both predicates are the
same ones used by Atlas96, including its stabilization timing. -/
theorem atlas96_odd_cyclic (s : Section e) (he : Central e)
    (adm : Admissible e f) (odd : Odd (Nat.card B)) :
    Vanishing s f ↔ StablyOnsite e f :=
  ⟨fun z ↦ (z.uniform_edge he adm).odd_cyclic he adm odd,necessity G B e he s f adm⟩

end Onsiteability
