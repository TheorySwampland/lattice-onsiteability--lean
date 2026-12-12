import Onsiteability.CenteredCell

/-! # Incidence of the two finite plane fields inside a periodic square -/

noncomputable section
namespace Onsiteability.Plaquette
open Density Density.Texture
open Onsiteability.Texture (Square Edge Edges rep reduce incidence X Y)
open scoped Classical
variable {N d k l : ℕ} [NeZero N] {z x i : Site} {M : Mask}
  {f g : Site → F₂}

def meshEdges (N : ℕ) (f g : Site → F₂) (e : Edge (Square N)) :=
  if e.1 then f (coord e.2) else g (coord e.2)

theorem mesh_incidence (h : 2*(k+1) < N)
    (a : ∀ z, f z ≠ 0 → z ∈ box k) (b : ∀ z, g z ≠ 0 → z ∈ box k) (v : Square N) :
    incidence (X N) (Y N) (meshEdges N f g) v = boundary f g (coord v) := by
  have hx := field_step h a (x := ex) (by simp [ex,mem_box]) v
  have hy := field_step h b (x := ey) (by simp [ey,mem_box]) v
  simp only [incidence,Texture.E,Texture.N,meshEdges,X,Y,Bool.false_eq_true,↓reduceIte,hx,hy,
    boundary,diff,sub_eq_add_neg,neg_bit]
  exact add_comm _ _

omit [NeZero N] in
theorem round_box (h : round l z = true) : z ∈ box l := by
  have a := of_decide_eq_true h
  rw [mem_box]
  have p : -(l:ℤ) ≤ z.1 ∧ z.1 ≤ l ∧ -(l:ℤ) ≤ z.2 ∧ z.2 ≤ l := by
    refine ⟨?_,?_,?_,?_⟩ <;> by_contra! y <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]
  omega

omit [NeZero N] in
theorem cells_iff : z ∈ cells l ↔ round l z = true :=
  ⟨fun m ↦ (Finset.mem_filter.mp m).2,fun h ↦ Finset.mem_filter.mpr ⟨round_box h,h⟩⟩

omit [NeZero N] in
theorem hits_edge (h : edge (round l) i z = true) :
    z ∈ cells l ∨ z+i ∈ cells l := by
  rw [cells_iff,cells_iff]
  exact Bool.or_eq_true_iff.mp h

omit [NeZero N] in
theorem edge_box (b : i ∈ box 1) (h : edge (round l) i z = true) : z ∈ box (l+1) := by
  rcases Bool.or_eq_true_iff.mp h with m|m
  · exact box_mono (Nat.le_succ _) (round_box m)
  have k := round_box m
  rw [mem_box] at b k ⊢
  simp only [Prod.fst_add,Prod.snd_add] at k
  omega

omit [NeZero N] in
theorem edge_clip (b : i ∈ box 1) (z : Site) (h : clip (edge (round l) i) f z ≠ 0) :
    z ∈ box (l+1) := by
  apply edge_box b
  by_contra m
  exact h (by simp [clip,keep,m])

omit [NeZero N] in
theorem side_hits (h : clip M (side (round l) i f) z ≠ 0) :
    M z = true ∧ round l z ≠ round l (z+i) := by
  constructor
  · by_contra m
    exact h (by simp [clip,keep,m])
  intro a
  exact h (by simp [clip,keep,side_eq,a])

omit [NeZero N] in
theorem side_box (b : i ∈ box 1) (z : Site) (h : clip M (side (round l) i f) z ≠ 0) :
    z ∈ box (l+1) := by
  apply edge_box b
  have m := (side_hits h).2
  unfold edge
  cases a : round l z <;> cases c : round l (z+i) <;> simp [a,c] at m ⊢

end Onsiteability.Plaquette
