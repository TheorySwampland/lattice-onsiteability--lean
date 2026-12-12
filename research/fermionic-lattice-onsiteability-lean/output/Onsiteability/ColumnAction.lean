import Onsiteability.OddOrderResult

/-! # Exact physical products on a complete resolution of the bosonic controls -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {R S : Region}
  {p : Resolution R I} {K : J → Region} {u v w : U} {F H : I → U} {a b : I → J → F₂}

theorem SignWord.OnColumn.flip {P : Op} (h : OnColumn P u v) (c : Commute (v⁻¹).val P) :
    OnColumn P u⁻¹ v⁻¹ := by
  have r := (h.left u⁻¹).right v⁻¹ c
  rw [inv_mul_cancel,one_mul,mul_inv_cancel_right] at r
  exact Eq.symm r

theorem SignWord.OnColumn.turn {P Q : Op} (h : OnColumn P u v)
    (a : conjugate w P = Q) : OnColumn Q (act w u) (act w v) := by
  subst Q
  rw [OnColumn,act_val,act_val,← map_mul,← map_mul,h]

theorem BlockAction.trivial (K : J → Region) : BlockAction K 1 0 := by
  refine ⟨LocalEven.one _,fun _ ↦ Normalizes.one _,fun i ↦ ?_⟩
  change act _ 1 = phase (bitSign 1) * 1
  simp [act_one]

/-- Each list of physical values may contain all scalar ordering phases. -/
structure ColumnAction (p : Resolution R I) (K : J → Region)
    (u : U) (F : I → U) (a : I → J → F₂) : Prop where
  sep : Disjoint (Finset.univ.sup K) R
  physical : ∀ i, BlockAction K (F i) (a i)
  column : ∀ i, OnColumn (p.P i) u (F i)

namespace ColumnAction
variable (h : ColumnAction p K u F a)
include h

theorem separate {z : U} (m : LocalEven (Finset.univ.sup K) z) (i : I) :
    Commute z.val (p.P i) :=
  commute_external (Prod.disjoint_iff.mp h.sep) m.1 m.2 (p.mem _)

theorem preserves : p.preserves F := fun i ↦ h.separate (h.physical i).localEven

theorem value : u = Resolution.select h.preserves :=
  Subtype.ext (p.ext_right fun i ↦ (h.column i).trans (Resolution.select_right h.preserves i).symm)

theorem fixed (i : I) : conjugate u (p.P i) = p.P i := by
  rw [h.value]
  exact Cut.ad_fixed (Resolution.select_commutes h.preserves i)

theorem mul (t : ColumnAction p K v H b) :
    ColumnAction p K (u*v) (fun i ↦ F i * H i) (a+b) :=
  ⟨h.sep,fun i ↦ (h.physical i).mul (t.physical i),fun i ↦
    ((t.column i).left u).trans ((h.column i).right _ (t.preserves i i))⟩

theorem inv : ColumnAction p K u⁻¹ (fun i ↦ (F i)⁻¹) a :=
  ⟨h.sep,fun i ↦ (h.physical i).inv,fun i ↦ (h.column i).flip
    (h.separate (h.physical i).localEven.inv i)⟩

theorem turn (y : I → I) (e : ∀ i, conjugate w (p.P (y i)) = p.P i)
    (m : IsEven w.val) (t : ∀ j, Normalizes w (K j)) :
    ColumnAction p K (act w u) (fun i ↦ act w (F (y i))) (a ∘ y) :=
  ⟨h.sep,fun i ↦ (h.physical (y i)).conjugated m t,
    fun i ↦ (h.column (y i)).turn (e i)⟩

end ColumnAction

end Onsiteability
