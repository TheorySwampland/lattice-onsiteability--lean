import Onsiteability.ResetStep

/-! # Exact telescoping in the chosen color order with the background operator retained -/

noncomputable section
namespace Onsiteability.LabelArray
open SignWord Density.Texture Cut Plaquette
open scoped Classical
variable {B J : Type} [Group B] [Fintype B] [Fintype J]
  {A T S : Finset Site} {m n : Site → Region} {K : J → Region}
  {P : Resolution (T.sup m) (T → B)}
  {F : (T → B) → U} {u v w : U} {L r k : ℕ}

variable {f : T → U} {l : List T}

theorem chain (h : ColumnAction P K u F 0) (M : Finset T) (d : l.Nodup)
    (j : ∀ i ∈ l, ColumnAction P K (f i) (jump F (M ∪ prior l i) i) 0) :
    ColumnAction P K (l.map f).prod
      (fun x ↦ F (rest M x) * (F (rest (M ∪ l.toFinset) x))⁻¹) 0 := by
  induction l generalizing M with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.toFinset_nil,Finset.union_empty,mul_inv_cancel]
    exact ⟨h.sep,fun _ ↦ BlockAction.trivial _,fun _ ↦ rfl⟩
  | cons i l ih =>
    obtain ⟨z,e⟩ := List.nodup_cons.mp d
    have t := j i (List.mem_cons_self ..)
    rw [prior_head,Finset.union_empty] at t
    have a := ih (insert i M) e (fun k hk ↦ by
      have g := j k (List.mem_cons_of_mem _ hk)
      rw [prior_tail _ (show i ≠ k from fun w ↦ z (w.symm ▸ hk)),
        Finset.union_insert,← Finset.insert_union] at g
      exact g)
    have v := t.mul a
    simp only [jump,mul_assoc,inv_mul_cancel_left,zero_add,Finset.insert_union] at v
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.union_insert]
    exact v

theorem telescope (h : ColumnAction P K u F 0) (d : l.Nodup)
    (s : l.toFinset = Finset.univ)
    (j : ∀ i, ColumnAction P K (f i) (jump F (prior l i) i) 0) :
    (l.map f).prod = u * (F 1)⁻¹ := by
  have z := chain (f := f) h ∅ d (fun i _ ↦ by rw [Finset.empty_union]; exact j i)
  simp only [s,Finset.empty_union,rest_none,rest_all] at z
  have m : ColumnAction P K (F 1) (fun _ ↦ F 1) 0 :=
    ⟨h.sep,fun _ ↦ h.physical 1,fun _ ↦ rfl⟩
  exact Subtype.ext (P.ext_right fun x ↦ (z.column x).trans ((h.mul m.inv).column x).symm)

theorem before_order {κ : Type} [DecidableEq κ] (keys : Finset κ) (key : T → κ)
    (hk : ∀ i, key i ∈ keys) : (scheduleOrder keys key).toFinset = Finset.univ := by
  ext i
  rw [List.mem_toFinset,(order_perm keys key hk).mem_iff,Finset.mem_toList]

end Onsiteability.LabelArray
