import Onsiteability.ActiveCut

/-! # A bounded circuit with zero block degrees for the full ratio to the background -/

noncomputable section
namespace Onsiteability.LabelArray
open Density.Texture Cut Plaquette
open scoped Classical
variable {B J : Type} [Group B] [Fintype B] [Fintype J]
  {A S : Finset Site} {m n : Site → Region} {K : J → Region} {L r k : ℕ}
  {P : Resolution ((torus L).sup m) (torus L → B)}
  {F : (torus L → B) → U} {u v : U}

theorem reset_schedule (a : LabelArray n m (torus L) P)
    (h : ColumnAction P K u F 0) (v₀ : 0 < L)
    (loc : LocalEven (A.sup n) u) (t : Travels n (torus L) L r u)
    (period : 2*r+1 ∣ L) (room : ∀ i ∈ A, window L r i ⊆ S) :
    NeutralOn P K n S L (coloringBound r) (u * (F 1)⁻¹) := by
  let key := fun i : torus L ↦ wrap (2*r+1) i.val
  let ord := scheduleOrder (box r) key
  have hk (i : torus L) : key i ∈ box r := wrap_mem (by omega : 0 < 2*r+1) i
  choose f m c off using fun i : torus L ↦
    a.step h loc.2 (window_self i.property r) (window_subset v₀ r _) (t.window i.property)
      (prior ord i)
  let g : torus L → Gate := fun i ↦ ⟨window L r i,f i⟩
  have vl : ValidCircuit n (torus L) L (coloringBound r) (schedule (box r) key g) := by
    apply schedule_valid _ _ _ (le_max_right ..)
    · intro i
      exact ⟨window_nonempty ..,Finset.coe_subset.mpr (window_subset v₀ _ _),
        fun _ hx _ hy ↦ (window_small L r i _ hx _ hy).widen (le_max_left ..),m i⟩
    intro i j ne eq
    apply window_disjoint period _ eq
    rw [wrap_of_mem i.property,wrap_of_mem j.property]
    exact fun y ↦ ne (Subtype.ext y)
  refine ⟨_,cutoff_valid vl S,(Neutral.scheduled (box r) key g (fun i ↦ ⟨_,c i⟩)).cut S,?_⟩
  have away (i : torus L) (hi : ¬ (g i).support ⊆ S) : (g i).op = 1 :=
    off i A loc (fun t ↦ hi (room _ t))
  rw [schedule_drop _ _ _ away,schedule_value]
  exact telescope (f := f) h (order_nodup _ _) (before_order _ _ hk) c

end Onsiteability.LabelArray
