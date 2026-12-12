import Onsiteability.TorusCovariance

/-! # Half-open square tiling of every centered torus with the chosen period -/

namespace Onsiteability.Face
open Tangent Relabel

def placeAt (n : ℕ) {N : ℕ} (i : Grid N) := move (2*n*N) (shift (2*n) (gridPoint i))
def tile (n : ℕ) {N : ℕ} (i : Grid N) := (square n).image (placeAt n i)

variable {n N : ℕ} {i j : Grid N} {x y : Site}

theorem centered (h : x ∈ square n) : x + (0,(n:ℤ)) ∈ torus (2*n) := by
  rw [mem_square] at h
  simp only [torus,Finset.mem_product,mem_segment,Prod.fst_add,Prod.snd_add]
  omega

theorem unique_offset (a : x ∈ square n) (b : y ∈ square n)
    (h : placeAt n i x = placeAt n j y) : x = y := by
  have e := congrArg (wrap (2*n)) h
  unfold placeAt move at e
  rw [wrap_smaller (dvd_mul_right ..),wrap_smaller (dvd_mul_right ..),
    wrap_add_period,wrap_add_period] at e
  have c := congrArg (fun t ↦ wrap (2*n) (t + (0,(n:ℤ)))) e
  rw [wrap_add_wrap,wrap_add_wrap,wrap_of_mem (centered a),wrap_of_mem (centered b)] at c
  exact add_right_cancel c

theorem tiled_apart (p : 0 < n) (d : i ≠ j) : Disjoint (tile n i) (tile n j) := by
  refine Finset.disjoint_left.mpr fun z a b ↦ ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨y,hy,h⟩ := Finset.mem_image.mp b
  obtain rfl := unique_offset hy hx h
  have k := congrArg (fun t ↦ wrap (2*n*N) (t + -y)) h
  simp only [placeAt,move,wrap_add_wrap,add_right_comm y _ (-y),add_neg_cancel,zero_add] at k
  exact d (grid_injective (by positivity : 0 < 2*n) k.symm)

theorem tile_card (n : ℕ) (i : Grid N) : (tile n i).card = (2*n)*(2*n) := by
  have u : Set.InjOn (placeAt n i) (square n) := fun _ a _ b h ↦ unique_offset a b h
  rw [tile,Finset.card_image_of_injOn u,square,inset,Finset.card_product,Int.card_Ico,Int.card_Ico]
  congr 1 <;> omega

theorem torus_card (L : ℕ) : (torus L).card = L*L := by
  rw [torus,Finset.card_product,segment,Int.card_Ico]
  congr 1 <;> omega

theorem tiled (p : 0 < n) (q : 0 < N) :
    (Finset.univ : Finset (Grid N)).biUnion (tile n) = torus (2*n*N) := by
  have d : (↑(Finset.univ : Finset (Grid N)) : Set (Grid N)).PairwiseDisjoint (tile n) :=
    fun _ _ _ _ h ↦ tiled_apart p h
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact member (by positivity) _ _
  rw [torus_card,Finset.card_biUnion d]
  simp only [tile_card,Finset.sum_const,Finset.card_univ,Grid,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem tiled_region (p : 0 < n) (q : 0 < N) (t : Site → Region) :
    (Finset.univ : Finset (Grid N)).sup (fun i ↦ (tile n i).sup t) = (torus (2*n*N)).sup t := by
  rw [← tiled p q]
  exact (Finset.sup_biUnion ..).symm

end Onsiteability.Face
