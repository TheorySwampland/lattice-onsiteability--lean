import Onsiteability.EdgeChart

/-! # Identify the straight part of the active grid and exclude nearby branches -/

namespace Onsiteability.Face.Side
open Tangent

variable {n N w a M J : ℕ} {x y : Site} {i : Grid N} {d : Side}

def inside (w : ℕ) (x : ℤ) : Prop := -(w:ℤ) ≤ x ∧ x < w
def span (M w : ℕ) (x : Site) : Prop := inside M x.1 ∧ inside w x.2

theorem box_room (pn : 0 < n) (p : 3 ≤ N) (h : J ≤ n) : 2*(n+J) < 2*n*N := by
  have t := Nat.mul_le_mul_left (2*n) p
  omega

theorem span_box (h : span M w x) (m : M ≤ n) (b : w ≤ n) : x ∈ box n := by
  rw [mem_box]
  unfold span inside at h
  omega

theorem point_middle (d : Side) (i : Grid N) (s : a ≤ n) (h : span (n-a) w x) :
    d.point n i x ∈ d.middle n w a i := by
  rw [point_eq]
  apply Finset.mem_image_of_mem
  unfold span inside at h
  cases d <;> simp only [orient,origin,rect,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,
    Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.fst_swap,Prod.snd_swap,id_eq] <;> omega

theorem point_strip (d : Side) (i : Grid N) (h : span n w x) (b : w ≤ n) :
    d.point n i x ∈ strip n N w := by
  rw [point_eq]
  unfold span inside at h
  by_cases k : x.2 < 0
  · apply strip_in i
    apply Finset.mem_image_of_mem
    rw [frame,Finset.mem_sdiff,mem_square,mem_inset]
    cases d <;> simp [orient,origin] <;> omega
  let z := d.orient x + d.origin n - shift (2*n) d.axis
  have e : placeAt n i (d.orient x + d.origin n) = placeAt n (d.next i) z := by
    rw [← d.next_place,show z+shift (2*n) d.axis = _ from sub_add_cancel ..]
  rw [e]
  apply strip_in (d.next i)
  apply Finset.mem_image_of_mem
  rw [frame,Finset.mem_sdiff,mem_square,mem_inset]
  cases d <;> simp [z,orient,origin,axis,shift] <;> omega

theorem transverse (pn : 0 < n) (d : Side) (i : Grid N)
    (v : d.point n i x ∈ strip n N w)
    (l : -(n:ℤ)+w ≤ x.1 ∧ x.1 < (n:ℤ)-w)
    (b : -2*(n:ℤ)+w ≤ x.2 ∧ x.2 < 2*(n:ℤ)-w) : inside w x.2 := by
  rw [point_eq] at v
  constructor
  · by_contra! e
    apply Finset.disjoint_left.mp (inner_apart pn w i) _ v
    apply Finset.mem_image_of_mem
    rw [mem_inset]
    cases d <;> simp [orient,origin] <;> omega
  · by_contra! e
    let z := d.orient x + d.origin n - shift (2*n) d.axis
    have eq : placeAt n i (d.orient x + d.origin n) = placeAt n (d.next i) z := by
      rw [← d.next_place,show z+shift (2*n) d.axis = _ from sub_add_cancel ..]
    rw [eq] at v
    apply Finset.disjoint_left.mp (inner_apart pn w (d.next i)) _ v
    apply Finset.mem_image_of_mem
    rw [mem_inset]
    cases d <;> simp [z,orient,origin,axis,shift] <;> omega

theorem chart_close (pn : 0 < n) (p : 3 ≤ N) (len : M+w+J ≤ n)
    (hx : span M w (d.chart n i x)) (e : Near (2*n*N) J x y) :
    close J (d.chart n i x) (d.chart n i y) :=
  close_of_near_box (span_box hx (by omega : M ≤ n) (by omega))
    (d.chart_mem i pn (by omega) y) (d.chart_near i e) (box_room pn p (by omega))

theorem no_branch (pn : 0 < n) (p : 3 ≤ N) (len : M+w+J ≤ n)
    (hx : span M w (d.chart n i x)) (hy : y ∈ strip n N w) (e : Near (2*n*N) J x y) :
    inside w (d.chart n i y).2 := by
  have q := chart_close pn p len hx e
  have v : d.point n i (d.chart n i y) ∈ strip n N w := by
    rw [point_chart d i (strip_sub pn (by omega) w hy)]
    exact hy
  unfold span inside at hx
  unfold close at q
  exact transverse pn d i v (by omega) (by omega)

end Onsiteability.Face.Side
