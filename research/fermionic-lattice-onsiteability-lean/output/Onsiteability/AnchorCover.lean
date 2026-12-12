import Onsiteability.PackedDensity

/-! # Lifting a wrapped anchor hitting the core back to the plane -/

noncomputable section
namespace Onsiteability.Plaquette
open Density
open Onsiteability.Texture (Square rep reduce reprEquiv reduce_rep rep_offset)
variable {L q d r k N : ℕ} {A S M : Finset Site} {z : Site}

def Covers (S M : Finset Site) (p a : ℕ) :=
  ∀ z, ∀ y ∈ window 0 a (shift p z), y ∈ S → z ∈ M

theorem anchor_center (p a : ℕ) (z : Site) : shift p z ∈ window 0 a (shift p z) :=
  Finset.mem_image.mpr ⟨0,by simp [mem_box],by rw [add_zero,wrap_zero]⟩

theorem reduce_period (N : ℕ) (k : Site) : reduce N (shift N k) = 0 := by
  ext <;> simp [reduce,shift]

theorem anchor_lift [NeZero N] {p a : ℕ} (eq : L = p*N) {v : Square N} {y : Site}
    (h : y ∈ window L a (shift p (rep v))) :
    ∃ z, reduce N z = v ∧ y ∈ window 0 a (shift p z) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨u,e⟩ := wrap_eq_add L (shift p (rep v) + i)
  refine ⟨rep v - shift N u,?_,Finset.mem_image.mpr ⟨i,hi,?_⟩⟩
  · rw [map_sub,reduce_period,reduce_rep,sub_zero]
  have m (x y : Site) : shift p (x-y) = shift p x - shift p y := by
    ext <;> simp [shift,mul_sub]
  rw [wrap_zero,m,← shift_mul,← eq,sub_add_eq_add_sub,sub_eq_iff_eq_add]
  exact e

theorem anchor_reduce [NeZero N] (z : Site) :
    ∃ k, rep (reduce N z) = z + shift N k := by
  obtain ⟨i,t⟩ := rep_offset (0 : Square N) z
  have h : rep (0 : Square N) = 0 := by simp [rep]
  rw [zero_add,h,zero_add] at t
  exact ⟨i,t⟩

theorem anchor_wrap [NeZero N] {p : ℕ} (eq : L = p*N) (z i : Site) :
    wrap L (shift p (rep (reduce N z)) + i) = wrap L (shift p z + i) := by
  obtain ⟨k,h⟩ := anchor_reduce (N := N) z
  rw [h,shift_add,← shift_mul,← eq,add_right_comm,wrap_add_period]

theorem anchor_inj [NeZero N] {p : ℕ} (eq : L = p*N) (hp : 0 < p)
    (place : ∀ z ∈ M, shift p z ∈ torus L) : Set.InjOn (reduce N) M := by
  intro x hx y hy e
  have t (z) (hz : z ∈ M) :
      wrap L (shift p (rep (reduce N z))) = shift p z := by
    simpa only [add_zero,wrap_of_mem (place z hz)] using anchor_wrap eq z 0
  exact shift_injective hp (by rw [← t x hx,← t y hy,e])

theorem Covers.away [NeZero N] {p a : ℕ} (h : Covers S M p a) (eq : L = p*N)
    {v : Square N} (hv : v ∉ M.image (reduce N)) :
    Disjoint (window L a (shift p (rep v))) S := by
  refine Finset.disjoint_left.mpr fun y hy ys ↦ ?_
  obtain ⟨z,e,m⟩ := anchor_lift eq hy
  exact hv (Finset.mem_image.mpr ⟨z,h z y m ys,e⟩)

end Onsiteability.Plaquette
