import Onsiteability.MeasuredGrade

/-!
# Blocking away the scalar weak terms while retaining the four-class

This is the scalar version of Degree.Lifts.clear. It requires no
primitive for the last group cocycle.
-/

noncomputable section
namespace Onsiteability.Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L]

def BlockLift (N : ℕ) (d : G → Rule L A) (a b : G → G → Rule L A)
    (c : G → G → G → Rule L A) : Prop :=
  (∀ g h, d₁ pull (fun x ↦ square (move ex) (move ey) N (d x)) g h =
    div (move ex ^ N) (move ey ^ N) (a g h) (b g h)) ∧
  ∀ g h k, d₂ pull a g h k + (move (L := L) (A := A) ey ^ N - 1) (c g h k) = 0 ∧
    d₂ pull b g h k - (move (L := L) (A := A) ex ^ N - 1) (c g h k) = 0

theorem d₃_end (ρ : G → End A) {X : End A} (hx : ∀ g, Commute (ρ g) X)
    (a : G → G → G → A) (g h k l : G) :
    d₃ ρ (fun g h k ↦ X (a g h k)) g h k l = X (d₃ ρ a g h k l) := by
  simp only [d₃,map_add,map_sub,commute_at (hx l)]

theorem clear_third [Fintype G] (p q : Point)
    (u : G → G → Rule L A) (t : G → G → G → Rule L A)
    (h : ∀ i j k, ∃ r, d₂ pull u i j k + (move (L := L) (A := A) p - 1) (t i j k) = const L r)
    (k : ∀ i j l m, ∃ r, d₃ pull t i j l m = const L r) :
    let N := Fintype.card G
    ∃ a : G → G → Rule L A, (∀ i j, (move (L := L) (A := A) q ^ N - 1) (a i j) =
      (move (L := L) (A := A) q ^ N - 1) (sweep (move p) N (u i j))) ∧
      ∀ i j l, d₂ pull a i j l + (move (L := L) (A := A) p ^ N - 1) (t i j l) = 0 := by
  let N := Fintype.card G
  let w := fun i j l ↦ d₂ pull u i j l + (move (L := L) (A := A) p - 1) (t i j l)
  have fixed (i j l) : Fixed (pull (G := G)) (move p) (move q) (w i j l) := by
    obtain ⟨r,e⟩ := h i j l
    unfold w
    rw [e]
    exact ⟨move_const ..,move_const ..,fun _ ↦ pull_const ..⟩
  have closed (i j l m) : d₃ pull w i j l m = 0 := by
    obtain ⟨r,e⟩ := k i j l m
    unfold w
    rw [d₃_add,d₃_d₂ pull mul_pull,d₃_end pull
      (fun s ↦ (pull_comm s p).sub_right (Commute.one_right _)),e,end_sub,
      move_const,end_id,sub_self,zero_add]
  let v := weakPrimitive w
  have hv (i j l) : d₂ pull v i j l = N • w i j l :=
    weakPrimitive_spec pull closed (fun s i j l ↦ (fixed i j l).2.2 s) i j l
  refine ⟨fun i j ↦ sweep (move p) N (u i j) - v i j,fun i j ↦ ?_,fun i j l ↦ ?_⟩
  · have z : move q (v i j) = v i j :=
      weakPrimitive_fixed (fun i j l ↦ (fixed i j l).2.1) _ _
    have y (n : ℕ) : (move q ^ n) (v i j) = v i j := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ,end_mul,z,ih]
    rw [map_sub,end_sub (move q ^ _) 1 (v i j),y,end_id,sub_self,sub_zero]
  rw [d₂_sub,d₂_end pull (fun s ↦ sweep_comm (pull_comm s p) N),hv,← sweep_fixed (fixed i j l).1]
  unfold w
  rw [map_add,← end_mul (sweep (move p) _) (move (L := L) (A := A) p - 1),sweep_diff]
  abel

theorem Lifts.clear [Finite G] {d : G → Rule L A} {a b : G → G → Rule L A}
    {c : G → G → G → Rule L A} (h : Lifts d a b c) (o : L) :
    ∃ x y, BlockLift (Nat.card G) d x y c := by
  let _ := Fintype.ofFinite G
  obtain ⟨x,hx,qx⟩ := clear_third ey ex a c
    (fun g i j ↦ by obtain ⟨r,_,e,_⟩ := h.2 g i j; exact ⟨r,e⟩)
    (fun g i j k ↦ ⟨_,h.constant o g i j k⟩)
  obtain ⟨y,hy,qy⟩ := clear_third ex ey b (fun g i j ↦ -c g i j)
    (fun g i j ↦ by
      obtain ⟨_,s,_,e⟩ := h.2 g i j
      exact ⟨s,by rw [map_neg,← sub_eq_add_neg]; exact e⟩)
    (fun g i j k ↦ by
      refine ⟨-strong o c g i j k,?_⟩
      rw [map_neg,← h.constant o]
      simp only [d₃,map_neg]
      abel)
  rw [Nat.card_eq_fintype_card]
  refine ⟨x,y,fun g i ↦ ?_,fun g i j ↦ ⟨qx g i j,?_⟩⟩
  · rw [d₁_end pull (fun s ↦ square_comm (pull_comm s ex) (pull_comm s ey) _),h.1,
      block_div (move_comm ex ey),div,div,hx,hy]
  simpa only [map_neg,sub_eq_add_neg] using qy g i j

end Onsiteability.Density
