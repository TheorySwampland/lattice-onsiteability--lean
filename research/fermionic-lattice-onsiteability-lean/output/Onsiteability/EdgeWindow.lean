import Onsiteability.EdgeCircle

/-! # Actual sites in a measured edge window and uniform placement of its gates -/

noncomputable section
namespace Onsiteability.Face
open Tangent

def gateBound (b J : ℕ) := 4+2*b+16*(J*J)

theorem gate_ge (b J : ℕ) : 4 ≤ gateBound b J := by unfold gateBound; omega

theorem scale_one (r j m : ℕ) : 1 ≤ scale r j m :=
  (show (1:ℝ) ≤ radius r j m by exact_mod_cast radius_pos r j m).trans (radius_le ..)

namespace Side
open scoped Classical

variable {n N b M J : ℕ} {x : Site} {a c : ℝ}

theorem window_small (d : Side) (i : Grid N) (pn : 0 < n) (p : 3 ≤ N) (pm : 0 < M)
    (ha : 0 < a) (hc : c ≤ 2*M) (ac : c ≤ a + 16*((J:ℝ)*J)) :
    Small (2*n*N) (gateBound b J) ((d.circle n b pm i).slice a c) := by
  intro x hx y hy
  obtain ⟨mx,⟨_,bx⟩,lx,ux⟩ := (d.reading_slice pm i n b ha hc).mp hx
  obtain ⟨my,⟨_,by'⟩,ly,uy⟩ := (d.reading_slice pm i n b ha hc).mp hy
  have e : |((d.chart n i x).1:ℝ) - (d.chart n i y).1| ≤ 16*((J:ℝ)*J) :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have e' : |(d.chart n i x).1 - (d.chart n i y).1| ≤ (16:ℤ)*(J*J) := by exact_mod_cast e
  have u := strip_sub pn (by omega : 0 < N) b
  have t : close (gateBound b J) (d.chart n i x) (d.chart n i y) := by
    rw [abs_le] at e'
    unfold close gateBound
    unfold inside at bx by'
    constructor <;> omega
  have v := d.point_near i n t
  rwa [d.point_chart i (u mx),d.point_chart i (u my)] at v

theorem window_site (d : Side) (i : Grid N) (pn : 0 < n) (p : 3 ≤ N)
    (pm : 0 < M) (pb : 0 < b) (size : M+b ≤ n)
    (ha : 0 < a) (hc : c ≤ 2*M) (ac : a+1 ≤ c) :
    ((d.circle n b pm i).slice a c).Nonempty := by
  let x : Site := (⌈a⌉-(M:ℤ),0)
  have l := Int.le_ceil a
  have t := Int.ceil_lt_add_one a
  have low : (0:ℤ) ≤ ⌈a⌉ := by exact_mod_cast (show (0:ℝ) ≤ ⌈a⌉ by linarith)
  have up : ⌈a⌉ < 2*(M:ℤ) := by exact_mod_cast (show (⌈a⌉:ℝ) < 2*M by linarith)
  have v : span M b x := by simp only [span,inside,x]; omega
  have k : span n b x := by simp only [span,inside,x]; omega
  have e := box_subset (box_room pn p (Nat.zero_le n))
  rw [Nat.add_zero] at e
  have h := e (span_box v (by omega) (by omega))
  refine ⟨d.point n i x,(d.reading_slice pm i n b ha hc).mpr ?_⟩
  rw [d.chart_point i h]
  refine ⟨d.point_strip i k (by omega),v,?_⟩
  simp only [x,Int.cast_sub,Int.cast_natCast,sub_add_cancel]
  exact ⟨l,by linarith⟩

theorem window_middle (d : Side) (i : Grid N) (pn : 0 < n) (p : 0 < N)
    (pm : 0 < M) (size : M ≤ n) (ha : 0 < a) (hc : c ≤ 2*M) :
    (d.circle n b pm i).slice a c ⊆ d.middle n b (n-M) i := by
  intro x hx
  obtain ⟨q,v,_⟩ := (d.reading_slice pm i n b ha hc).mp hx
  have t := d.point_middle (n := n) (a := n-M) i (by omega)
    (x := d.chart n i x) (w := b) (by rw [Nat.sub_sub_self size]; exact v)
  rwa [point_chart d i (strip_sub pn p b q)] at t

end Side

variable {N n D j k r m b M : ℕ} {pn : 0 < n} {G B : Type} [Group G] [Group B] [Finite B]
  {e : Extension G B} {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U}
  {A T : G →* U} {P : Grid N → G →* U} {s : Section e}

theorem TileData.straight_index (h : TileData e f D j r k pn v R Y)
    (eq : GridEquations s f n D j r k m Y v R A T P) (p : 3 ≤ N)
    (hn : threshold (bufferNat (r+1)) ≤ n) (pm : 0 < M)
    (room : 24*scale r j m ≤ 2*M) (wide : gridWidth r k j ≤ b) (size : M+b+radius r j m ≤ n)
    (d : Side) (i : Grid N) (x y : B) :
    (measured (d.circle n b pm i) f.cell D).Reads
      (edge s A T Y P i (d.next i) x y) (scale r j m) 1 :=
  h.edge_index eq (by omega) hn (d.circle_step pn p pm size i) room rfl wide _ _ x y

end Onsiteability.Face
