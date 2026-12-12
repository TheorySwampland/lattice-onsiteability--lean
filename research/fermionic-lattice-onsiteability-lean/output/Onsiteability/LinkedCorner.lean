import Onsiteability.LinkedGate

/-! # Exact correspondence of the occupied edge arenas at a vertex -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {M N n a b : ℕ} {p : 6 ≤ M} {i k : Grid N} {l : Grid M} {x : Site}

theorem home_offset (pn : 0 < n) (p : 6 ≤ M) (ha : a ≤ n) (h : x ∈ corner n a (home p)) :
    x ∈ box (2*n) ∧ (n:ℤ)-a ≤ x.1 ∧ x.1 < (n:ℤ)+a ∧ -(a:ℤ) ≤ x.2 ∧ x.2 < a := by
  obtain ⟨z,u,v,w,t,rfl⟩ := corner_offset h
  have b : z ∈ box (2*n) := by rw [mem_box]; omega
  rw [place_home pn p (box_mono (by omega) b)]
  exact ⟨b,u,v,w,t⟩

theorem corner_map (pn : 0 < n) (p : 6 ≤ M) (ha : a ≤ n) (i : Grid N) :
    (corner n a (home p)).image (placeAt n i) = corner n a i := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact corner_of_offset ha (home_offset pn p ha hy).2
  intro h
  obtain ⟨z,u,v,w,t,rfl⟩ := corner_offset h
  have b : z ∈ box (4*n) := by rw [mem_box]; omega
  refine Finset.mem_image.mpr ⟨z,?_,rfl⟩
  have c := corner_of_offset (i := home p) ha ⟨u,v,w,t⟩
  rwa [place_home pn p b] at c

theorem anchor_touches {d : Side} {r : ℕ} (pn : 0 < n) (q : 0 < N) (room : a+b ≤ n)
    (hx : x ∈ corner n a i) (h : x ∈ d.middle n b r k) : touches i k := by
  obtain ⟨y,hy,u⟩ := (Side.near_tiles pn h).1
  exact corner_touches pn room (corner_cone pn q room hx (tile_sub pn q k hy) u) hy

theorem Links.arena_iff (h : Links p i l k) (pn : 0 < n) (q : 6 ≤ N) (d : Side) (hb : b ≤ n)
    (a : ℕ) (hx : x ∈ box (4*n)) :
    placeAt n i x ∈ d.middle n b a k ↔ x ∈ d.middle n b a l := by
  rw [← h.arena pn d hb a]
  refine ⟨fun t ↦ ?_,fun t ↦ Finset.mem_image_of_mem _ t⟩
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp t
  have f : y ∈ box (4*n) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact (h.location pn (rect_box d hb a hz)).1
  exact place_inj i (window_sub pn q) f hx e ▸ hy

theorem corner_hits (pn : 0 < n) (p : 6 ≤ M) (q : 6 ≤ N) (room : a+b ≤ n)
    (hx : x ∈ corner n a (home p)) (i : Grid N) (r : ℕ)
    (z : ∃ j : Bond N, placeAt n i x ∈ arena n b r j) :
    ∃ j : Bond M, x ∈ arena n b r j := by
  obtain ⟨⟨d,k⟩,hk⟩ := z
  have h : placeAt n i x ∈ corner n a i := by
    rw [← corner_map pn p (by omega : a ≤ n)]
    exact Finset.mem_image_of_mem _ hx
  obtain ⟨l,t⟩ := links_to p (anchor_touches pn (by omega) room h hk)
  have b' := (home_offset pn p (by omega) hx).1
  exact ⟨(d,l),(t.arena_iff pn q d (by omega : b ≤ n) r (box_mono (by omega) b')).mp hk⟩

end Onsiteability.Face
