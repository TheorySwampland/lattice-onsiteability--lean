import Onsiteability.MaskCurrent

/-! # Each bit of a masked pair word is detected inside one bounded window -/

noncomputable section
namespace Onsiteability.Plaquette
open Density Density.Texture
open Onsiteability.Texture (Square Edge Edges rep reduce incidence X Y)
open scoped Classical
variable {N d k l : ℕ} [NeZero N] {z x i : Site} {M : Mask}
  {f g : Site → F₂}
variable {B : Type} [Group B] {u t : B → Bits B} {c : B → B → Bits B}
  {w : Config B} {a : Bits B}
open Interaction Face
variable {y : Config B} {v : Square N}

omit [Group B] [NeZero N] in
theorem step_sample (h : Periodic (d*N) w) (z : Site) (a : Bits B) (i : Square N) :
    sample d w a (coord i + z) = sample d w a (rep i + z) := by
  obtain ⟨l,t⟩ := wrap_eq_add N (rep i)
  have e : translate (shift d (rep i+z)) w = translate (shift d (coord i+z)) w := by
    funext m
    unfold translate
    conv_lhs =>
      rw [t,add_right_comm,shift_add,← shift_mul,add_right_comm,Onsiteability.Texture.period_shift h l]
    rfl
  exact (congrArg (fun x ↦ evaluate x a) e).symm

omit [Group B] [NeZero N] in
theorem local_sample (dep : Depends k a) (hw : Periodic (d*N) w) (hy : Periodic (d*N) y)
    (e : SameAt (reach k d) (cellCenter d v) w y) (hz : z ∈ box 1) :
    sample d w a (coord v + z) = sample d y a (coord v + z) := by
  rw [step_sample hw,step_sample hy]
  apply dep
  intro l hl
  simp only [translate,shift_add,add_assoc]
  apply e
  rw [add_comm]
  exact box_mono (show k+d*1 ≤ reach k d by unfold reach; omega)
    (translated_mem_box hl hz)

omit [Group B] [NeZero N] in
theorem disk_test {u t : Bits B} (b : Bounds k u t)
    (hw : Periodic (d*N) w) (hy : Periodic (d*N) y) (i : Edge (Square N))
    (e : SameAt (reach k d) (cellCenter d i.2) w y) :
    diskEdges N l d w u t i = diskEdges N l d y u t i := by
  have p := local_sample b.1 hw hy e (z := 0) (by simp [mem_box])
  have q := local_sample b.2 hw hy e (z := 0) (by simp [mem_box])
  simp only [add_zero] at p q
  simp only [diskEdges,meshEdges,clip,p,q]

omit [Group B] [NeZero N] in
theorem rim_test (dep : Depends k a) (hw : Periodic (d*N) w) (hy : Periodic (d*N) y)
    (i : Edge (Square N)) (e : SameAt (reach k d) (cellCenter d i.2) w y) :
    rimEdges N l d M w a i = rimEdges N l d M y a i := by
  have p := local_sample dep hw hy e (z := 0) (by simp [mem_box])
  have q := local_sample dep hw hy e (z := ex) (by simp [mem_box,ex])
  have r := local_sample dep hw hy e (z := ey) (by simp [mem_box,ey])
  simp only [add_zero] at p
  simp only [rimEdges,meshEdges,clip,side_eq,p,q,r]

end Onsiteability.Plaquette
