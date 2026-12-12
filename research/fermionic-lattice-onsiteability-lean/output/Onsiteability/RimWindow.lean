import Onsiteability.SitePermutation

/-!
# One active register per site on the square rim

Eight units of lifted arclength cover a nearest-neighbor physical
step. The four regions for the top cut are exact half-open intervals
of columns in the row of height -1.
-/

noncomputable section
namespace Onsiteability.Tangent
open Real

def belt (n r : ℕ) {t : Site → Region} (h : Geometric t) (p : 0 < n) : CircleNet where
  n := t
  separated := h.separated
  active := frame n r
  coord := coord n
  period := (disk n).circumference
  pos := by change 0 < 2*π*n; positivity

variable {n r : ℕ} {t : Site → Region} {x : Site}

theorem belt_step (h : Geometric t) (p : 0 < n) (hr : 2*r ≤ n) (j : ℕ) :
    (belt n r h p).Step 0 j (8*(j:ℝ)) := by
  -- Step only depends on the coordinates and active set.
  let c : Cell := ⟨1,by decide,fun _ ↦ ⟨0,0⟩,fun _ _ ↦ rfl⟩
  exact frame_step p hr c j

theorem rim_room (hn : threshold 8 ≤ n) : 800 ≤ n := room (by decide) hn

theorem rim_period (hn : threshold 8 ≤ n) : 16*8 ≤ (disk n).circumference := by
  have h : (800:ℝ) ≤ n := by exact_mod_cast rim_room hn
  change 16*8 ≤ 2*π*n
  nlinarith [two_le_pi]

def row (a b : ℤ) : Finset Site := Finset.Ico a b ×ˢ {-1}

theorem row_mem {a b : ℤ} : x ∈ row a b ↔ (a ≤ x.1 ∧ x.1 < b) ∧ x.2 = -1 := by
  simp only [row,Finset.mem_product,Finset.mem_Ico,Finset.mem_singleton]

theorem row_sub (hn : threshold 8 ≤ n) {a b : ℤ} (l : -24 ≤ a) (q : b ≤ 24) :
    row a b ⊆ rim n := by
  intro x hx
  have := rim_room hn
  rw [row_mem] at hx
  rw [mem_rim]
  omega

theorem rim_slice (h : Geometric t) (pn : 0 < n) {k : ℕ} (p : 1 ≤ k) (hn : threshold k ≤ n)
    (a b : ℤ) (l : -(3*(k:ℤ)) ≤ a) (q : b ≤ 3*(k:ℤ)) :
    (belt n 1 h pn).slice (between n a) (between n b) = row (-b) (-a) := by
  let z := belt n 1 h pn
  ext x
  have near (y : Site) (u : y ∈ z.active) (j : ℤ) :
      |offset n y j| ≤ 4*(k:ℝ) → y ∈ box (11*k) := frame_near p hn p u
  rw [columns (s := z) p hn rfl rfl near l q,row_mem]
  change x ∈ frame n 1 ∧ _ ↔ _
  by_cases hx : x ∈ box (12*k)
  · rw [frame_window p hn p hx]
    simp only [mem_box] at hx ⊢
    omega
  · have e : x ∉ box (11*k) := fun q ↦ hx (box_mono (by omega) q)
    simp only [e,false_and,and_false,false_iff]
    rw [mem_box] at hx
    omega

theorem rim_arc (h : Geometric t) (pn : 0 < n) (hn : threshold 8 ≤ n)
    (a b : ℤ) (l : -24 ≤ a) (q : b ≤ 24) :
    (belt n 1 h pn).arc (between n a) (between n b) = (row (-b) (-a)).sup t := by
  rw [CircleNet.arc,rim_slice h pn (by decide : 1 ≤ 8) hn a b (by omega) (by omega)]
  rfl

theorem rim_ratio (h : Geometric t) (pn : 0 < n) (hn : threshold 8 ≤ n) (u : U) :
    (belt n 1 h pn).flow u 8 (between n 0) =
      Cut.ratio u ((row 0 16).sup t) ((row (-8) 8).sup t) ((row 8 24).sup t) ((row 0 8).sup t) := by
  have f := rim_arc h pn hn
  have e (a : ℤ) : between n a = between n 0 + a := by unfold between; push_cast; ring
  have L := f (-16) 0 (by decide) (by decide)
  have I := f (-8) 8 (by decide) (by decide)
  have O := f (-24) (-8) (by decide) (by decide)
  have V := f (-8) 0 (by decide) (by decide)
  rw [e (-16)] at L
  rw [e (-8),e 8] at I
  rw [e (-24),e (-8)] at O
  rw [e (-8)] at V
  unfold CircleNet.flow CircleNet.left CircleNet.band CircleNet.outsideL CircleNet.halfL
  norm_num [sub_eq_add_neg] at L I O V ⊢
  rw [L,I,O,V]

end Onsiteability.Tangent
