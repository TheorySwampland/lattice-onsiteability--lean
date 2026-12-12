import Onsiteability.FlatWindow
import Onsiteability.DefectMatch

/-! # Match a physical disk and a square by the actual, unrotated input gates -/

noncomputable section
namespace Onsiteability.Tangent

variable {n N k r m : ℕ} {x y : Site}

theorem frame_step (p : 0 < n) (hr : 2*r ≤ n) (c : Cell) (j : ℕ) :
    (boundary n r c p).Step 0 j (8*(j:ℝ)) := by
  intro x hx y hy near k
  have l : 2*(r:ℝ) ≤ n := by exact_mod_cast hr
  have lower (z : Site) (hz : z ∈ frame n r) : (n:ℝ) ≤ 2*‖position z - (disk n).center‖ := by
    have q := frame_lower hz
    unfold vector at q
    linarith
  obtain ⟨z,hz⟩ := near
  rw [show shift 0 z = 0 from by simp [shift],add_zero] at hz
  obtain ⟨i,hi⟩ := angular_near _ _ (Nat.cast_nonneg n) (lower x hx) (lower y hy)
  rw [sub_sub_sub_cancel_right] at hi
  refine ⟨k+i,?_⟩
  have eq : (boundary n r c p).lift x k - (boundary n r c p).lift y (k+i) =
      n * ((position x - (disk n).center).arg - (position y - (disk n).center).arg - i*(2*Real.pi)) := by
    simp only [CircleNet.lift,boundary,coord,vector,Disk.circumference,disk,Int.cast_add]
    ring
  rw [eq]
  linarith [close_norm hz]

theorem close_box (b : x ∈ box (11*k)) (hk : m ≤ k) (h : close m x y) : y ∈ box (12*k) := by
  rw [mem_box] at b ⊢
  unfold close at h
  omega

theorem window_input (p : 1 ≤ k) (h : threshold k ≤ n) (t : threshold k ≤ N)
    {a b : ℤ} (e : x ∈ window r k a b) :
    x ∈ (disk n).sites 0 ∧ x ∈ square N := by
  obtain ⟨u,v,_⟩ := Finset.mem_filter.mp e
  have w := box_mono (by omega : 11*k ≤ 12*k) u
  exact ⟨(disk_sites p h w).mpr v.2,(square_window p t w).mpr v.2⟩

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {L : ℕ} {T : Finset Site}

theorem top_match (p : 1 ≤ k) (h : threshold k ≤ n) (t : threshold k ≤ N)
    (hr : r ≤ k) (hm : 3*m*(3*m) ≤ k) (hd : (disk n).Large r) (pn : 0 < N)
    (v : f.Gates s L m T) (sub : (disk n).sites 0 ⊆ T) (sub' : square N ⊆ T) (g j : B) :
    let d := (plainCut (disk n)).circle f.cell hd
    let q := boundary N r f.cell pn
    d.flow (f.theta s L ((disk n).sites 0) g j) k (between n 0) =
      q.flow (f.theta s L (square N) g j) k (between N 0) := by
  dsimp only
  rw [(disk_flat p h hr f.cell hd).flow,(square_flat p t hr f.cell pn).flow]
  apply Cut.ratio_agree
  refine v.matching sub sub' (fun _ hx ↦ (window_input p h t hx).1)
    (fun _ hx ↦ (window_input p h t hx).2) ?_ g j
  intro x hx y hy
  have b := close_box (Finset.mem_filter.mp hx).1 hm hy
  exact (disk_sites p h b).trans (square_window p t b).symm

end Onsiteability.Tangent
