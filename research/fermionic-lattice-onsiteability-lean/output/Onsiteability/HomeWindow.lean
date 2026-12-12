import Onsiteability.FullShift

/-!
# Compare the four faces at the origin with an arbitrary target vertex

The origin torus is only a temporary reference. A window of radius
four face half-lengths fits all the offsets used below.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

variable {M N n a b : ℕ} {i k : Grid N} {l : Grid M} {x : Site}

def home (p : 6 ≤ M) : Grid M := (⟨0,by omega⟩,⟨0,by omega⟩)

theorem window_room (pn : 0 < n) (p : 6 ≤ M) (ha : a ≤ n) :
    2*(4*n+a) < 2*n*M := by
  have z := Nat.mul_le_mul_left (2*n) p
  omega

theorem window_sub (pn : 0 < n) (p : 6 ≤ M) : box (4*n) ⊆ torus (2*n*M) :=
  box_subset (by simpa using window_room pn p (Nat.zero_le n))

theorem square_box (n : ℕ) : square n ⊆ box (2*n) := by
  intro x hx
  rw [mem_square] at hx
  rw [mem_box]
  omega

theorem rect_box (d : Side) (hb : b ≤ n) (a : ℕ) : d.rect n b a ⊆ box (2*n) := by
  intro x hx
  rw [mem_box]
  cases d <;> simp only [Side.rect,Finset.mem_product,Finset.mem_Ico] at hx <;> omega

theorem place_home (pn : 0 < n) (p : 6 ≤ M) (hx : x ∈ box (4*n)) :
    placeAt n (home p) x = x := by
  rw [placeAt,move,show shift (2*n) (gridPoint (home p)) = 0 by
    ext <;> simp [home,gridPoint,shift],add_zero,wrap_of_mem (window_sub pn p hx)]

theorem middle_home (pn : 0 < n) (p : 6 ≤ M) (d : Side) (hb : b ≤ n) (a : ℕ) :
    d.middle n b a (home p) = d.rect n b a := by
  have m := (rect_box d hb a).trans (box_mono (show 2*n ≤ 4*n by omega))
  exact (Finset.image_congr (g := id) fun _ hx ↦ place_home pn p (m hx)).trans Finset.image_id

def Links (p : 6 ≤ M) (i : Grid N) (l : Grid M) (k : Grid N) : Prop :=
  (l = home p ∧ k = i) ∨
  (l = Side.top.next (home p) ∧ k = Side.top.next i) ∨
  (l = Side.right.next (home p) ∧ k = Side.right.next i) ∨
  (l = Side.top.next (Side.right.next (home p)) ∧ k = Side.top.next (Side.right.next i))

variable {p : 6 ≤ M}

theorem links_from (i : Grid N) (h : touches (home p) l) : ∃ k, Links p i l k := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨_,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩

theorem links_to (p : 6 ≤ M) (h : touches i k) : ∃ l, Links p i l k := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨_,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩

theorem Links.label {B : Type} {z : Grid M → B} {y : Grid N → B}
    (h : Links p i l k) (e : around (home p) z = around i y) : z l = y k := by
  simp only [around,Prod.mk.injEq] at e
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

theorem Links.location (h : Links p i l k) (pn : 0 < n) (hx : x ∈ box (2*n)) :
    placeAt n l x ∈ box (4*n) ∧ placeAt n i (placeAt n l x) = placeAt n k x := by
  have a {z} (m : z ∈ box (4*n)) :
      placeAt n (home p) z ∈ box (4*n) ∧ placeAt n i (placeAt n (home p) z) = placeAt n i z :=
    by rw [place_home pn p m]; exact ⟨m,rfl⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a (box_mono (by omega) hx)
  all_goals
    simp only [← Side.next_place]
    apply a
    rw [mem_box] at hx ⊢
    simp only [Side.axis,shift,Prod.fst_add,Prod.snd_add,Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_one]
    omega

end Onsiteability.Face
