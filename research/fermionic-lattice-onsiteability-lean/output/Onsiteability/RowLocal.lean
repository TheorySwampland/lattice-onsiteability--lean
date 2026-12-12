import Onsiteability.GridField
import Onsiteability.OrderedSchedule
import Onsiteability.Readout

/-!
# Each order correction reads a fixed patch

The order can vary with the volume. At a fixed edge, the sign reads only
the other endpoints of that edge and the finitely many entries in a single
row of the order form. The test uses a radius-two patch of coarse cells.
-/

noncomputable section
namespace Onsiteability.Texture

open SignWord Density Density.Texture

variable {L B : Type} [Group B] (q : L → B) (χ : B → B → Bit)
  {n : ℕ} [NeZero n] {w w' : Config L}

theorem periodic_offset (hw : Density.Periodic n w) (v : Square n) (z d : Site) :
    w (rep (v + reduce n z) + d) = w (rep v + (z+d)) := by
  obtain ⟨k,hk⟩ := rep_offset v z
  rw [hk,add_right_comm,period_shift hw k,add_assoc]

theorem box_pair {z d : Site} (hz : z ∈ box 1) (hd : d ∈ box 1) : z+d ∈ box 2 := by
  obtain ⟨h₁,h₂⟩ := mem_box.mp hz
  obtain ⟨h₃,h₄⟩ := mem_box.mp hd
  rw [mem_box,Prod.fst_add,Prod.snd_add]
  omega

theorem assignment_row (hw : Density.Periodic n w) (hw' : Density.Periodic n w') {v : Square n}
    (h : ∀ z ∈ box 2, w (rep v+z) = w' (rep v+z)) (b : Bool) {z : Site} (hz : z ∈ box 1) :
    assignment q χ w (b,v + reduce n z) = assignment q χ w' (b,v + reduce n z) := by
  have hs (d : Site) (hd : d ∈ box 1) :
      w (rep (v + reduce n z) + d) = w' (rep (v + reduce n z) + d) := by
    rw [periodic_offset hw,periodic_offset hw',h _ (box_pair hz hd)]
  have he : (if b then ey else ex) ∈ box 1 := by cases b <;> simp [mem_box,ex,ey]
  simp only [assignment,sample,eval_edge,translate,hs 0 (by simp [mem_box]),hs _ he]

theorem corrected_equal (hw : Density.Periodic n w) (hw' : Density.Periodic n w')
    (u : Edge (Square n) → U) (l : List (Edge (Square n))) (i : Edge (Square n))
    (h : ∀ z ∈ box 2, w (rep i.2+z) = w' (rep i.2+z)) :
    corrected (form (X n) (Y n)) u l i (assignment q χ w) =
      corrected (form (X n) (Y n)) u l i (assignment q χ w') := by
  obtain ⟨d,v⟩ := i
  have hs := assignment_row q χ hw hw' h
  have h₀ (b : Bool) : assignment q χ w (b,v) = assignment q χ w' (b,v) := by
    simpa using hs b (z := 0) (by simp [mem_box])
  refine corrected_congr _ _ (h₀ d) ?_
  intro a b he
  have h₁ (k : Bool) : a (k,v) = b (k,v) := he _ (h₀ k)
  have h₂ : a (false,v+Y n) = b (false,v+Y n) :=
    he _ (hs false (z := ey) (by simp [ey,mem_box]))
  have h₃ (k : Bool) : a (k,v-X n) = b (k,v-X n) := by
    simpa only [map_neg,sub_eq_add_neg,X] using
      he _ (hs k (z := -ex) (by simp [ex,mem_box]))
  have h₄ : a (false,v-X n+Y n) = b (false,v-X n+Y n) := by
    simpa only [map_add,map_neg,sub_eq_add_neg,add_assoc,X,Y] using
      he _ (hs false (z := -ex + ey) (by simp [ex,ey,mem_box]))
  rw [form_atom,form_atom]
  simp only [row,E,N,h₁,h₂,h₃,h₄]

variable {I : Type} [Fintype I] {net : Site → Region} {s r : ℕ}

/-- The finite readout controls the actual gate, including any inversion
signs, at range r + 2s. Here s is the physical side of one coarse cell. -/
theorem corrected_detectable (p : Readout L I net (s*n) s n r)
    (u : Edge (Square n) → U) (l : List (Edge (Square n))) (i : Edge (Square n)) :
    p.toResolution.distinguishes
      (fun j ↦ corrected (form (X n) (Y n)) u l i (assignment q χ (p.label j)))
      ((window (s*n) (r+s*2) (shift s (rep i.2))).sup net) := by
  intro a b hab
  have he : ∃ z ∈ box 2, p.label a (rep i.2 + z) ≠ p.label b (rep i.2 + z) := by
    by_contra! h
    exact hab (corrected_equal q χ (p.periodic a) (p.periodic b) u l i h)
  obtain ⟨z,hz,hn⟩ := he
  obtain ⟨Z,hm,ht⟩ := p.test _ a b hn
  rw [shift_add] at hm
  exact ⟨Z,localAlg_mono (Finset.sup_mono (window_enlarge hz _ _ _)) hm,ht⟩

end Onsiteability.Texture
