import Onsiteability.ActualPairs

/-! # Centered representatives for the small round mask inside a much larger torus -/

noncomputable section
namespace Onsiteability.Plaquette
open Density
open Onsiteability.Texture (Square rep reduce reduce_rep rep_offset period_shift X Y)
open scoped Classical
variable {N d k p L : ℕ} [NeZero N] {z x : Site} {i : Square N}

def coord (i : Square N) : Site := wrap N (rep i)

theorem coord_mem (i : Square N) : coord i ∈ torus N := wrap_mem (NeZero.pos N) _

theorem coord_reduce (z : Site) : coord (reduce N z) = wrap N z := by
  obtain ⟨a,h⟩ := anchor_reduce (N := N) z
  rw [coord,h,wrap_add_period]

theorem coord_id (hz : z ∈ torus N) : coord (reduce N z) = z :=
  (coord_reduce z).trans (wrap_of_mem hz)

theorem reduce_coord (i : Square N) : reduce N (coord i) = i := by
  obtain ⟨a,t⟩ := wrap_eq_add N (rep i)
  have h := congrArg (reduce N) t
  rw [reduce_rep,map_add,reduce_period,add_zero] at h
  exact h.symm

theorem coord_plus (i : Square N) (x : Site) :
    coord (i + reduce N x) = wrap N (coord i + x) := by
  rw [← coord_reduce,map_add,reduce_coord]

theorem centered_window (eq : L = p*N) (i : Square N) (r : ℕ) :
    window L r (shift p (rep i)) = window L r (shift p (coord i)) := by
  have l := anchor_wrap eq (coord i)
  rw [reduce_coord] at l
  exact Finset.image_congr (fun j _ ↦ l j)

theorem coord_at {v : Square N} (eq : L = p*N)
    (h : z ∈ window L k (shift p (rep v))) :
    ∃ y, coord v = wrap N y ∧ z ∈ window 0 k (shift p y) := by
  obtain ⟨y,t,m⟩ := anchor_lift eq h
  exact ⟨y,by rw [← t,coord_reduce],m⟩

omit [NeZero N] in
theorem plane_window (s : window 0 k x ⊆ torus L) :
    window L k x = window 0 k x := by
  apply Finset.image_congr
  intro i hi
  have u : x+i ∈ window 0 k x := Finset.mem_image.mpr ⟨i,hi,wrap_zero _⟩
  simp only [wrap_zero,wrap_of_mem (s u)]

theorem coord_step (h : 2*(k+1) < N) (s : x ∈ box 1) (i : Square N)
    (m : coord i ∈ box k ∨ coord (i + reduce N x) ∈ box k) :
    coord (i + reduce N x) = coord i + x := by
  rcases m with a|a
  · rw [coord_plus]
    apply wrap_of_mem
    apply box_subset h
    rw [mem_box] at a s ⊢
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  have b : coord (i + reduce N x) - x ∈ torus N := by
    apply box_subset h
    rw [mem_box] at a s ⊢
    simp only [Prod.fst_sub,Prod.snd_sub]
    omega
  have e := coord_id b
  rw [map_sub,reduce_coord,add_sub_cancel_right] at e
  rw [e,sub_add_cancel]

omit [NeZero N] in
theorem sample_coord {B : Type} {x : Config B} (h : Periodic (d*N) x)
    {A : Type} [AddCommGroup A] (f : Density.Rule B A) (i : Square N) :
    sample d x f (rep i) = sample d x f (coord i) := by
  obtain ⟨w,k⟩ := wrap_eq_add N (rep i)
  have e : translate (shift d (rep i)) x = translate (shift d (coord i)) x := by
    funext z
    unfold translate
    conv_lhs => rw [k,shift_add,← shift_mul,add_right_comm,period_shift h w]
    rfl
  exact congrArg (fun t ↦ evaluate t f) e

omit [NeZero N] in
theorem field_period {B : Type} (vol : 0 < L) (eq : L = p*N) (x : torus L → B) :
    Periodic N (Face.torusField vol p x) := by
  have h (z : Site) : translate (N • z) (Face.torusField vol p x) = Face.torusField vol p x := by
    have a : N • z = shift N z := by ext <;> simp [shift]
    funext i
    apply congrArg x
    apply Subtype.ext
    change wrap L (shift p (N • z + i)) = wrap L (shift p i)
    rw [a,add_comm,shift_add,← shift_mul,← eq,wrap_add_period]
  exact ⟨h ex,h ey⟩

theorem field_step {C : Type} [Zero C] (h : 2*(k+1) < N)
    {f : Site → C} (locality : ∀ z, f z ≠ 0 → z ∈ box k)
    (s : x ∈ box 1) (i : Square N) :
    f (coord (i + reduce N x)) = f (coord i + x) := by
  by_cases a : f (coord (i + reduce N x)) = 0
  · by_cases b : f (coord i + x) = 0
    · exact a.trans b.symm
    rw [coord_plus,wrap_of_mem (box_subset (by omega : 2*k < N) (locality _ b))]
  rw [coord_step h s i (Or.inr (locality _ a))]

end Onsiteability.Plaquette
