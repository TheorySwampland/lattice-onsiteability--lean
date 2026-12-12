import Onsiteability.TranslatedFace

/-!
# A periodic grid strip and its actual complement

The inset light cone is proved in the torus metric without imposing
an extra choice of fundamental domain at a seam.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

def inner (n k : ℕ) {N : ℕ} (i : Grid N) := (inset n k).image (placeAt n i)
def strip (n N k : ℕ) :=
  (Finset.univ : Finset (Grid N)).biUnion fun i ↦ (frame n k).image (placeAt n i)

variable {n N k j : ℕ} {i : Grid N} {x y : Site}

theorem inner_sub (n k : ℕ) (i : Grid N) : inner n k i ⊆ tile n i :=
  Finset.image_mono _ (inset_sub n k)

theorem strip_in (i : Grid N) : (frame n k).image (placeAt n i) ⊆ strip n N k :=
  fun _ hx ↦ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩

theorem strip_sub (pn : 0 < n) (p : 0 < N) (k : ℕ) : strip n N k ⊆ torus (2*n*N) := by
  intro x hx
  obtain ⟨i,_,t⟩ := Finset.mem_biUnion.mp hx
  exact tile_sub pn p i (Finset.image_mono _ (show frame n k ⊆ square n from Finset.sdiff_subset) t)

theorem strip_mono (e : j ≤ k) : strip n N j ⊆ strip n N k := by
  intro x hx
  obtain ⟨i,_,t⟩ := Finset.mem_biUnion.mp hx
  exact strip_in i (Finset.image_mono _ (frame_mono e) t)

theorem inner_apart (pn : 0 < n) (k : ℕ) (i : Grid N) :
    Disjoint (inner n k i) (strip n N k) := by
  refine Finset.disjoint_left.mpr fun x hx h ↦ ?_
  obtain ⟨j,_,y⟩ := Finset.mem_biUnion.mp h
  by_cases e : i = j
  · subst j
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp y
    obtain ⟨p,t⟩ := Finset.mem_sdiff.mp hb
    exact t (unique_offset (inset_sub n k ha) p eq.symm ▸ ha)
  exact Finset.disjoint_left.mp (tiled_apart pn e) (inner_sub n k i hx)
    (Finset.image_mono _ (show frame n k ⊆ square n from Finset.sdiff_subset) y)

theorem inner_cone (a : x ∈ inner n (k+j) i) (b : y ∈ torus (2*n*N))
    (v : Near (2*n*N) j x y) : y ∈ inner n k i := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨m,t⟩ := v
  let u := y + shift (2*n*N) m - placeAt n i z
  have q : u.1.natAbs ≤ j ∧ u.2.natAbs ≤ j := close_rev t
  have e : z+u ∈ inset n k := by
    rw [mem_inset] at hz ⊢
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  refine Finset.mem_image.mpr ⟨z+u,e,?_⟩
  let p := shift (2*n) (gridPoint i)
  change wrap (2*n*N) (z+u+p) = _
  rw [add_right_comm,← wrap_add_wrap (2*n*N) (z+p) u]
  change wrap (2*n*N) (placeAt n i z + u) = _
  rw [show placeAt n i z + u = y + shift (2*n*N) m by unfold u; abel,wrap_add_period,wrap_of_mem b]

theorem strip_support {t : Site → Region} {u : U} (pn : 0 < n) (p : 0 < N)
    (l : LocalEven ((torus (2*n*N)).sup t) u)
    (h : ∀ i : Grid N, ∀ X ∈ localAlg ((inner n k i).sup t), conjugate u X = X) :
    LocalEven ((strip n N k).sup t) u := by
  let C := torus (2*n*N) \ strip n N k
  have cover : ∀ x ∈ C, ∃ i : Grid N, x ∈ inner n k i := by
    intro x hx
    obtain ⟨m,b⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,a,y,rfl⟩ := tile_cases pn p m
    exact ⟨i,Finset.mem_image_of_mem _ (show a ∈ inset n k from by
      by_contra v
      exact b (strip_in i (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨y,v⟩))))⟩
  have eq : Cut.AgreesOn u 1 (C.sup t) := by
    refine Cut.AgreesOn.aggregate fun x hx X hX ↦ ?_
    obtain ⟨i,y⟩ := cover x hx
    rw [conjugate_one]
    exact h i _ (localAlg_mono (Finset.le_sup y) hX)
  refine l.trim (S := C.sup t) ?_ (fun X hx ↦ (eq X hx).trans (conjugate_one X))
  rw [← Finset.sup_union,Finset.union_sdiff_of_subset (strip_sub pn p k)]

end Onsiteability.Face
