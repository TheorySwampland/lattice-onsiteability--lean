import Onsiteability.Cone
import Onsiteability.Disk
import Onsiteability.Window

/-!
# Finite torus cutoffs on disks

Quantitative light cones for the necessity direction, in the disk convention of
the statement. A very large torus can be chosen after the disk. Its compiled
circuit need not be a translate of any other torus's witness.
-/

noncomputable section
namespace Onsiteability

@[simp] theorem position_re (x : Site) : (position x).re = x.1 := by simp [position]
@[simp] theorem position_im (x : Site) : (position x).im = x.2 := by simp [position]

theorem in_coord_interval {x : ℤ} {c t : ℝ} (h : |(x : ℝ) - c| ≤ t) :
    x ∈ Finset.Icc ⌊c-t⌋ ⌈c+t⌉ := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hl : (⌊c-t⌋ : ℤ) ≤ x := by
    have hx : ((⌊c-t⌋ : ℤ) : ℝ) ≤ (x : ℝ) := (Int.floor_le _).trans (by linarith)
    exact_mod_cast hx
  have hu : x ≤ ⌈c+t⌉ := by
    have hx : (x : ℝ) ≤ ((⌈c+t⌉ : ℤ) : ℝ) := le_trans (by linarith : (x : ℝ) ≤ c+t) (Int.le_ceil _)
    exact_mod_cast hx
  exact Finset.mem_Icc.mpr ⟨hl,hu⟩

theorem Disk.mem_sites {D : Disk} {t : ℝ} {x : Site} :
    x ∈ D.sites t ↔ ‖position x - D.center‖ ≤ D.radius + t := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h⟩
  · apply in_coord_interval
    simpa only [Complex.sub_re, position_re] using
      (Complex.abs_re_le_norm (position x - D.center)).trans h
  · apply in_coord_interval
    simpa only [Complex.sub_im, position_im] using
      (Complex.abs_im_le_norm (position x - D.center)).trans h

theorem Disk.mono (D : Disk) {s t : ℝ} (h : s ≤ t) : D.sites s ⊆ D.sites t :=
  fun _ hx ↦ mem_sites.mpr ((mem_sites.mp hx).trans (by gcongr))

private theorem coord_close {a b : ℤ} {r : ℕ} (h : (a-b).natAbs ≤ r) :
    |(a : ℝ) - b| ≤ r := by
  have h1 : -(r : ℤ) ≤ a - b := by omega
  have h2 : a - b ≤ (r : ℤ) := by omega
  rw [abs_le]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem close_norm {r : ℕ} {x y : Site} (h : close r x y) :
    ‖position x - position y‖ ≤ 2 * (r : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, position_re, position_re, Complex.sub_im, position_im, position_im, two_mul]
  exact add_le_add (coord_close h.1) (coord_close h.2)

theorem Disk.expand {D : Disk} {x y : Site} {t : ℝ} {r : ℕ}
    (hx : x ∈ D.sites t) (h : close r x y) : y ∈ D.sites (t + 2*r) := by
  apply mem_sites.mpr
  have h1 := mem_sites.mp hx
  have h2 := close_norm h
  have h3 := dist_triangle (position y) (position x) D.center
  simp only [dist_eq_norm] at h3
  rw [norm_sub_rev (position y) (position x)] at h3
  linarith

/-- The amount set aside for physical propagation and the final blocking diameter. -/
def margin (r : ℕ) : ℕ := 2*r*r + 2*r + 1

/-- Sufficient room for the entire disk on the centered torus. -/
def FitsDisk (D : Disk) (L r : ℕ) : Prop :=
  ∃ k, D.sites 0 ⊆ box k ∧ 2*(k+r) < L

theorem FitsDisk.close {D : Disk} {L r : ℕ} (h : FitsDisk D L r) {x y : Site}
    (hx : x ∈ D.sites 0) (hy : y ∈ torus L) (hn : Near L r x y) : Onsiteability.close r x y :=
  let ⟨_, hk, hl⟩ := h
  close_of_near_box (hk hx) hy hn hl

theorem FitsDisk.subset {D : Disk} {L r : ℕ} (h : FitsDisk D L r) : D.sites 0 ⊆ torus L := by
  obtain ⟨k,hk,hl⟩ := h
  exact hk.trans (box_subset (by omega))

theorem FitsDisk.large (D : Disk) (r : ℕ) : ∃ n, ∀ L, n ≤ L → FitsDisk D L r := by
  obtain ⟨k,hk⟩ := within_box (D.sites 0)
  exact ⟨2*(k+r)+1, fun _ h ↦ ⟨k,hk,h⟩⟩

/-- Finite regions of the forward light cone in physical coordinates. -/
def stages (D : Disk) (r i : ℕ) : Finset Site :=
  D.sites (-(margin r : ℝ) + (i : ℝ) * (2*r))

theorem stages_subset (D : Disk) {r i : ℕ} (h : i ≤ r) :
    stages D r i ⊆ D.sites (-(2*r : ℝ)) := by
  apply D.mono
  have hi : (i : ℝ) ≤ r := by exact_mod_cast h
  unfold margin
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) r)]

theorem disk_lightCone {D : Disk} {L r k : ℕ} {A : Finset Site} (hd : FitsDisk D L r)
    (ha : D.sites (-(2*r : ℝ)) ⊆ A) (hk : k ≤ r) :
    LightCone L r (torus L) A k (stages D r) := by
  refine ⟨fun i hi ↦ (stages_subset D (hi.trans hk)).trans ha, ?_⟩
  intro i hi
  constructor
  · apply D.mono
    push_cast
    nlinarith
  · intro x hx y hy hxy
    have hx' : x ∈ D.sites 0 :=
      D.mono (by simp) (stages_subset D ((Nat.le_of_lt hi).trans hk) hx)
    have he := Disk.expand (D := D) (t := -(margin r : ℝ) + (i : ℝ) * (2*r))
      hx (hd.close hx' hy hxy)
    exact D.mono (by push_cast; nlinarith) he

theorem cutoff_on_disk {net : Site → Region} (hs : Separated net)
    {D : Disk} {L r : ℕ} {A : Finset Site} {C : Circuit} (hd : FitsDisk D L r)
    (ha : D.sites (-(2*r : ℝ)) ⊆ A) (hc : ValidCircuit net (torus L) L r C)
    {X : Op} (hX : X ∈ localAlg ((D.core (margin r)).sup net)) :
    conjugate (value C) X = conjugate (value (cutoff A C)) X := by
  have hx : X ∈ localAlg ((stages D r 0).sup net) := by simpa [stages, Disk.core] using hX
  exact (circuit_lightCone hs hc.2 (disk_lightCone hd ha hc.1) hx).2

theorem cutoff_plane_valid {net : Site → Region} {D : Disk} {L r : ℕ} {A : Finset Site}
    {C : Circuit} (hd : FitsDisk D L r) (ha : A ⊆ D.sites 0)
    (hc : ValidCircuit net (torus L) L r C) :
    ValidCircuit net A 0 (margin r) (cutoff A C) := by
  have hr : r ≤ margin r := by unfold margin; omega
  have hv := cutoff_valid hc A
  refine ⟨hv.1.trans hr, fun l hl ↦ ⟨(hv.2 _ hl).1, fun g hg ↦ ?_⟩⟩
  obtain ⟨hne, hsub, hsmall, he⟩ := (hv.2 _ hl).2 g hg
  refine ⟨hne, hsub, ?_, he⟩
  intro x hx y hy
  have h := hd.close (ha (hsub hx)) (hd.subset (ha (hsub hy))) (hsmall x hx y hy)
  refine ⟨0, ?_⟩
  simpa [shift, close] using And.intro (h.1.trans hr) (h.2.trans hr)

end Onsiteability
