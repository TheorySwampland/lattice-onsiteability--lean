import Onsiteability.WindowMatch
import Onsiteability.DiskTable

/-!
# Support and two-way propagation on the entire square frame

A second, larger disk is used only to check the action on the deep
interior of the square. Scalar factors are retained in the frame.
-/

noncomputable section
namespace Onsiteability.Tangent

theorem enclose (A : Finset Site) (r : ℕ) :
    ∃ D : Disk, D.Large r ∧ A ⊆ D.core r := by
  obtain ⟨k,b⟩ := within_box A
  let D : Disk := ⟨0,20*buffer r + 2*k + r⟩
  refine ⟨D,by change 20*buffer r ≤ 20*buffer r + 2*k + r; linarith
    [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) r],?_⟩
  intro x hx
  obtain ⟨m,n⟩ := box_real.mp (b hx)
  rw [Disk.core,Disk.mem_sites]
  change ‖position x - 0‖ ≤ 20*buffer r + 2*k + r + -(r:ℝ)
  rw [sub_zero]
  have h := Complex.norm_le_abs_re_add_abs_im (position x)
  rw [position_re,position_im] at h
  linarith [buffer_pos r]

theorem inset_close {j n r : ℕ} {x y : Site} (h : x ∈ inset n r) (v : j ≤ r)
    (z : close j x y) : y ∈ square n := by
  rw [mem_inset] at h
  rw [mem_square]
  unfold close at z
  omega

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {L m r n : ℕ} {D : Disk}

theorem support (v : f.Gates s L m (D.sites 0)) (sub : square n ⊆ D.core r)
    (hr : 3*m*(3*m) ≤ r) (g h : B)
    (loc : LocalEven (((plainCut D).belt D r).sup ((plainCut D).net D r f.cell))
      (f.theta s L (D.sites 0) g h)) :
    LocalEven ((frame n r).sup f.cell.net) (f.theta s L (square n) g h) := by
  have a : square n ⊆ D.sites 0 := sub.trans (D.plain_valid r).1
  have t := (Family.theta_range (v.sub a) g h).localEven
  apply t.trim (S := (inset n r).sup f.cell.net)
  · rw [← Finset.sup_union,frame,Finset.sdiff_union_of_subset (inset_sub n r)]
  intro X hx
  have e := v.cut a (inset_sub n r) (fun _ _ _ b c ↦ inset_close b hr c) g h X hx
  rw [← e]
  rw [D.plain_net] at loc
  have d : Disjoint ((plainCut D).belt D r) (inset n r) :=
    (D.collar_disjoint r).symm.mono Finset.inter_subset_right ((inset_sub n r).trans sub)
  exact loc.fixes (f.cell.separated.on_sets d) hx

theorem boundary_range (v : f.Gates s L m (square n)) (pn : 0 < n) (hr : 2*r ≤ n)
    (hw : 8*(↑(3*(m*m):ℕ):ℝ) ≤ buffer r/10) (g h : B)
    (loc : LocalEven ((frame n r).sup f.cell.net) (f.theta s L (square n) g h)) :
    (boundary n r f.cell pn).Range (f.theta s L (square n) g h) (buffer r/10) := by
  have t := frame_step pn hr f.cell (3*(m*m))
  have q := Family.theta_range v g h
  have sub : frame n r ⊆ square n := Finset.sdiff_subset
  exact ⟨Cut.preserves_even loc.2,
    t.propagate hw f.cell.geometric loc (q.forward.shrink sub),
    t.propagate hw f.cell.geometric loc.inv (q.backward.shrink sub)⟩

end Onsiteability.Tangent
