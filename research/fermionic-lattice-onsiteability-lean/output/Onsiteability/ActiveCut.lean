import Onsiteability.ResetProduct

/-! # Dropping identity gates and measuring the support of a periodic window -/

noncomputable section
namespace Onsiteability

open scoped Classical
variable {L r : ℕ} {x y : Site} {D : Finset Site} {C : Circuit} {l : Layer}

theorem layer_drop (t : Gate → Bool) (l : Layer) (h : ∀ g ∈ l, t g = false → g.op = 1) :
    layerValue (l.filter t) = layerValue l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have a := ih fun j m ↦ h _ (List.mem_cons_of_mem _ m)
    cases e : t g
    · simp only [List.filter_cons_of_neg (by simp [e] : ¬ t g = true),a]
      simp [layerValue,h g (List.mem_cons_self ..) e]
    · rw [List.filter_cons_of_pos e]
      exact congrArg (g.op * ·) a

theorem cutoff_drop (h : ∀ l ∈ C, ∀ g ∈ l, ¬g.support ⊆ D → g.op = 1) :
    value (cutoff D C) = value C := by
  rw [value,cutoff,List.map_map,value]
  apply congrArg List.prod
  refine List.map_congr_left fun l hl ↦ layer_drop _ _ (fun g hg t ↦ ?_)
  exact h l hl g hg (of_decide_eq_false t)

theorem schedule_drop {ι κ : Type} [Fintype ι] [DecidableEq κ] (keys : Finset κ)
    (key : ι → κ) (g : ι → Gate) (h : ∀ i, ¬(g i).support ⊆ D → (g i).op = 1) :
    value (cutoff D (schedule keys key g)) = value (schedule keys key g) := by
  apply cutoff_drop
  intro l hl t ht
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact h i

theorem Near.window_mem (h : Near L r x y) (hy : y ∈ torus L) : y ∈ window L r x := by
  obtain ⟨z,t⟩ := h
  refine Finset.mem_image.mpr ⟨y + shift L z - x,?_,?_⟩
  · rw [mem_box]
    unfold close at t
    simp only [Prod.fst_sub,Prod.snd_sub]
    omega
  rw [add_sub_cancel,wrap_add_period,wrap_of_mem hy]

theorem near_of_window (h : y ∈ window L r x) : Near L r x y := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨z,t⟩ := wrap_eq_add L (x+a)
  refine ⟨z,?_⟩
  rw [← t]
  rw [mem_box] at ha
  simp only [close,Prod.fst_add,Prod.snd_add]
  omega

theorem window_self (h : x ∈ torus L) (r : ℕ) : x ∈ window L r x :=
  (Near.refl _ _ _).window_mem h

theorem Travels.window {n : Site → Region} {u : U} (h : Travels n (torus L) L r u)
    {i : Site} (hi : i ∈ torus L) : Carries u (n i) ((Onsiteability.window L r i).sup n) := by
  have v : (torus L).filter (Near L r i) ⊆ Onsiteability.window L r i :=
    fun _ h ↦ (Finset.mem_filter.mp h).2.window_mem (Finset.mem_filter.mp h).1
  exact fun X hx ↦ localAlg_mono (Finset.sup_mono v) (h i hi _ hx)

end Onsiteability
