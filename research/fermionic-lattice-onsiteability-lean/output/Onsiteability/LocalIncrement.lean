import Onsiteability.PatchOrder

/-!
# A common density from a common one-site increment

The coefficient group may have torsion. Fixing a single label to a
reference value is the only local comparison required. Neither the
full phase nor its volume-dependent constant is taken as a density.
-/

noncomputable section
namespace Onsiteability.Interaction
open Texture Density Finset

variable {L A T : Type} [AddCommGroup A]

def mask [DecidableEq T] (o : L) (x : T → L) (s : Finset T) (i : T) : L :=
  if i ∈ s then x i else o

theorem mask_erase [DecidableEq T] (o : L) (x : T → L) (s : Finset T) (i : T) :
    mask o x (s.erase i) = Function.update (mask o x s) i o := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mask]
  · simp [mask,h,Function.update_of_ne]

def Depends (r : ℕ) (f : Density.Rule L A) :=
  ∀ x y : Config L, (∀ i ∈ box r, x i = y i) → evaluate x f = evaluate y f

def truncate (o : L) (x : Config L) : Config L := fun z ↦ if earlier z then x z else o

def density (o : L) (f : Density.Rule L A) : Density.Rule L A :=
  ⟨fun x ↦ evaluate (truncate o x) f,by
    obtain ⟨S,hS⟩ := f.property
    refine ⟨S,fun x y h ↦ hS _ _ (fun i hi ↦ ?_)⟩
    simp only [truncate,h i hi]⟩

variable {n r : ℕ} {o : L} {f : Density.Rule L A} {H : (Square n → L) → A}

def Increment (o : L) (f : Density.Rule L A) (H : (Square n → L) → A) : Prop :=
  ∀ (i : Square n) x, H x - H (Function.update x i o) =
    evaluate (fun z ↦ x (i + reduce n z)) f

theorem Increment.masked (h : Increment o f H) (x : Square n → L) {s : Finset (Square n)}
    (i : Square n) :
    difference i (H ∘ mask o x) s = evaluate (fun z ↦ mask o x s (i + reduce n z)) f := by
  rw [difference,Function.comp_apply,Function.comp_apply,mask_erase,h _ _]

theorem Increment.support (h : Increment o f H) (hf : Depends r f) (x : Square n → L)
    {u : Finset (Square n)} (hu : coefficient (H ∘ mask o x) u ≠ 0) {i : Square n}
    (hi : i ∈ u) : u ⊆ near n r i := by
  intro j hj
  by_contra ho
  have hij : i ≠ j := by
    intro e
    subst j
    exact ho (mem_image.mpr ⟨0,by simp [mem_box],by simp⟩)
  refine hu (off_pair _ (fun s ↦ ?_) hi hj)
  by_cases hs : i ∈ s
  · rw [h.masked x i,h.masked x i]
    apply hf
    intro z hz
    have hn : i + reduce n z ≠ j := fun e ↦ ho (mem_image.mpr ⟨z,hz,e⟩)
    simp [mask,hn]
  · have hn : i ∉ s.erase j := fun h' ↦ hs (mem_erase.mp h').2
    rw [difference,difference,erase_eq_of_notMem hs,erase_eq_of_notMem hn,sub_self,sub_self]

theorem Increment.at_past (h : Increment o f H) (hf : Depends r f) (hn : 2*r < n)
    (x : Square n → L) (i : Square n) :
    difference i (H ∘ mask o x) (past n r i) =
      evaluate (fun z ↦ x (i + reduce n z)) (density o f) := by
  rw [h.masked x i]
  apply hf
  intro z hz
  simp only [mask,past_iff hn hz,truncate]

theorem Increment.recover [NeZero n] (h : Increment o f H) (hf : Depends r f)
    (hn : 4*r < n) (x : Square n → L) :
    H x = H (fun _ ↦ o) +
      ∑ i : Square n, evaluate (fun z ↦ x (i + reduce n z)) (density o f) := by
  have he := Interaction.recover (H ∘ mask o x) (past n r)
    (fun _ h₁ h₂ ↦ last_in_clique hn h₁ (fun _ hi ↦ h.support hf x h₂ hi))
  have h₀ : mask o x ∅ = fun _ ↦ o := by funext i; simp [mask]
  have h₁ : mask o x univ = x := by funext i; simp [mask]
  simpa only [Function.comp_apply,h₀,h₁,h.at_past hf (by omega : 2*r < n)] using he

theorem Increment.total [NeZero n] (h : Increment o f H) (hf : Depends r f)
    (hn : 4*r < n) {w : Config L} (hw : Density.Periodic n w) :
    H (fun v ↦ w (rep v)) = H (fun _ ↦ o) + Density.total n w (density o f) := by
  rw [h.recover hf hn,total_square]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ ↦
    congrArg (fun x ↦ evaluate x (density o f)) (funext (periodic_at hw i)))

end Onsiteability.Interaction
