import Onsiteability.WeakDegree
import Onsiteability.GridField
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact blocking of the vertex torus

The coarse coordinate is a pair of residues. The fine coordinate is
the same pair of Fin indices used by the installed controlled circuits.
-/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture

variable {n d : ℕ} [NeZero n]

def blockEquiv (d n : ℕ) [NeZero n] : Texture.Square n × Grid d ≃ Grid (d*n) :=
  let p : Fin n × Fin d ≃ Fin (d*n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n d))
  ((Texture.reprEquiv n).prodCongr (Equiv.refl (Grid d))).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans (p.prodCongr p))

theorem block_location (i : Texture.Square n) (l : Grid d) :
    gridPoint (blockEquiv d n (i,l)) = shift d (Texture.rep i) + gridPoint l := by
  change (((l.1.val + d * i.1.val : ℕ) : ℤ), ((l.2.val + d * i.2.val : ℕ) : ℤ)) = _
  simp only [gridPoint,shift,Texture.rep,Prod.mk_add_mk,Nat.cast_add,Nat.cast_mul]
  exact Prod.ext (add_comm ..) (add_comm ..)

def groupAt (d : ℕ) (t : Grid (d*n) → Region) (i : Texture.Square n) :=
  (Finset.univ : Finset (Grid d)).sup (fun l ↦ t (blockEquiv d n (i,l)))

def degreeSum (d : ℕ) (a : Grid (d*n) → Bit) (i : Texture.Square n) :=
  ∏ l : Grid d, a (blockEquiv d n (i,l))

variable {t : Grid (d*n) → Region} {a : Grid (d*n) → Bit} {u : U}

theorem block_mono (t : Grid (d*n) → Region) (i : Texture.Square n) (l : Grid d) :
    t (blockEquiv d n (i,l)) ≤ groupAt d t i :=
  Finset.le_sup (f := fun j ↦ t (blockEquiv d n (i,j))) (Finset.mem_univ l)

theorem block_union (d : ℕ) (t : Grid (d*n) → Region) :
    Finset.univ.sup (groupAt d t) = Finset.univ.sup t := by
  apply le_antisymm
  · exact Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ Finset.le_sup (Finset.mem_univ _)
  refine Finset.sup_le fun j _ ↦ ?_
  obtain ⟨⟨i,l⟩,rfl⟩ := (blockEquiv d n).surjective j
  exact (block_mono t i l).trans (Finset.le_sup (Finset.mem_univ i))

theorem block_disjoint (p : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (i j : Texture.Square n) (e : i ≠ j) : Disjoint (groupAt d t i) (groupAt d t j) :=
  Finset.disjoint_sup_left.mpr fun _ _ ↦ Finset.disjoint_sup_right.mpr fun _ _ ↦
    p _ _ fun h ↦ e (congrArg Prod.fst ((blockEquiv d n).injective h))

theorem block_degree (p : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (l : ∀ i, EndDegree (t i) u (a i)) (i : Texture.Square n) :
    EndDegree (groupAt d t i) u (degreeSum d a i) := by
  refine EndDegree.union (t := fun j ↦ t (blockEquiv d n (i,j))) ?_ (fun _ _ ↦ l _)
  exact fun j _ k _ e ↦ p _ _ fun h ↦ e (congrArg Prod.snd ((blockEquiv d n).injective h))

theorem block_normalizes (h : ∀ j, Cut.Normalizes u (t j)) (i : Texture.Square n) :
    Cut.Normalizes u (groupAt d t i) :=
  le_antisymm (Cut.image_le (Carries.family (t := fun j ↦ t (blockEquiv d n (i,j)))
    fun _ _ ↦ (h _).carries))
    (Cut.le_image (Carries.family (t := fun j ↦ t (blockEquiv d n (i,j)))
      fun _ _ ↦ (h _).inv.carries))

end Onsiteability.Face
