import Onsiteability.VertexClass

/-!
# Remove the two constant weak terms while keeping the strong representative

The group average multiplies the weak cocycle by the group order.
Blocking supplies precisely this multiple. No division in the
coefficient group and no vanishing of the strong class are required.
-/

noncomputable section
namespace Onsiteability.Density.Degree

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L]
  {d a b : G → Rule L A} {c : G → G → Rule L A}

def BlockLift (N : ℕ) (d a b : G → Rule L A) (c : G → G → Rule L A) : Prop :=
  (∀ g, square (move ex) (move ey) N (d g) =
    div (move ex ^ N) (move ey ^ N) (a g) (b g)) ∧
  ∀ g h, d₁ pull a g h + (move (L := L) (A := A) ey ^ N - 1) (c g h) = 0 ∧
    d₁ pull b g h - (move (L := L) (A := A) ex ^ N - 1) (c g h) = 0

theorem clear_axis [Fintype G] (p q : Point)
    (u : G → Rule L A) (t : G → G → Rule L A)
    (h : ∀ g k, ∃ r, d₁ pull u g k + (move (L := L) (A := A) p - 1) (t g k) = const L r)
    (k : ∀ g h i, ∃ r, d₂ pull t g h i = const L r) :
    let N := Fintype.card G
    ∃ a : G → Rule L A, (∀ g, (move (L := L) (A := A) q ^ N - 1) (a g) =
      (move (L := L) (A := A) q ^ N - 1) (sweep (move p) N (u g))) ∧
      ∀ g h, d₁ pull a g h + (move (L := L) (A := A) p ^ N - 1) (t g h) = 0 := by
  let N := Fintype.card G
  let w := fun g h ↦ d₁ pull u g h + (move (L := L) (A := A) p - 1) (t g h)
  have fixed (g i) : Fixed (pull (G := G)) (move p) (move q) (w g i) := by
    obtain ⟨r,e⟩ := h g i
    unfold w
    rw [e]
    exact ⟨move_const ..,move_const ..,fun _ ↦ pull_const ..⟩
  have closed (g i j) : d₂ pull w g i j = 0 := by
    obtain ⟨r,e⟩ := k g i j
    unfold w
    rw [d₂_add,d₂_d₁ pull mul_pull,d₂_end pull
      (fun s ↦ (pull_comm s p).sub_right (Commute.one_right _)),e,end_sub,
      move_const,end_id,sub_self,zero_add]
  let v := average w
  have hv (g i) : d₁ pull v g i = N • w g i :=
    average_spec pull closed (fun s i j ↦ (fixed i j).2.2 s) g i
  refine ⟨fun i ↦ sweep (move p) N (u i) - v i,fun g ↦ ?_,fun g i ↦ ?_⟩
  · have z : move q (v g) = v g := by
      unfold v average
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (fixed g i).2.1
    have y (n : ℕ) : (move q ^ n) (v g) = v g := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ,end_mul,z,ih]
    rw [map_sub,end_sub (move (L := L) (A := A) q ^ N) 1 (v g),y,end_id,sub_self,sub_zero]
  rw [d₁_sub,d₁_end pull (fun s ↦ sweep_comm (pull_comm s p) N),hv,← sweep_fixed (fixed g i).1]
  unfold w
  rw [map_add,← end_mul (sweep (move p) _) (move (L := L) (A := A) p - 1),sweep_diff]
  abel

theorem Lifts.clear [Finite G] (h : Lifts d a b c) (o : L) :
    ∃ x y, BlockLift (Nat.card G) d x y c := by
  let _ := Fintype.ofFinite G
  obtain ⟨x,hx,qx⟩ := clear_axis ey ex a c
    (fun g i ↦ by obtain ⟨r,_,e,_⟩ := h.2 g i; exact ⟨r,e⟩)
    (fun g i j ↦ ⟨_,h.constant o g i j⟩)
  obtain ⟨y,hy,qy⟩ := clear_axis ex ey b (fun g i ↦ -c g i)
    (fun g i ↦ by
      obtain ⟨_,s,_,e⟩ := h.2 g i
      exact ⟨s,by rw [map_neg,← sub_eq_add_neg]; exact e⟩)
    (fun g i j ↦ by
      refine ⟨-strong o c g i j,?_⟩
      rw [map_neg,← h.constant o]
      simp only [d₂,map_neg]
      abel)
  rw [Nat.card_eq_fintype_card]
  refine ⟨x,y,fun g ↦ ?_,fun g i ↦ ⟨qx g i,?_⟩⟩
  · rw [h.1 g]
    change square _ _ _ (div (move ex) (move ey) (a g) (b g)) = _
    rw [block_div (move_comm ex ey),div,div,hx,hy]
  simpa only [map_neg,sub_eq_add_neg] using qy g i

end Onsiteability.Density.Degree
