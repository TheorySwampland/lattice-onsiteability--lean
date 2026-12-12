import Onsiteability.MobileImage

/-!
# Copy the site representations with the same face translations

The original choice of auxiliary and reference actions may vary by site.
The new actions repeat the entire prototype on the disjoint half-open tiles.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel
open scoped Classical

variable {n N D : ℕ} {c : Cell} {i : Grid N} {w : U}

theorem tile_sub (pn : 0 < n) (p : 0 < N) (i : Grid N) :
    tile n i ⊆ torus (2*n*N) := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact member (by positivity) _ _

theorem tile_cases (pn : 0 < n) (p : 0 < N) {x : Site} (h : x ∈ torus (2*n*N)) :
    ∃ i : Grid N, ∃ a ∈ square n, placeAt n i a = x := by
  rw [← tiled pn p] at h
  obtain ⟨j,_,m⟩ := Finset.mem_biUnion.mp h
  exact ⟨j,Finset.mem_image.mp m⟩

theorem paste {Y : Type} [Nonempty Y] (pn : 0 < n) (b : Grid N → Site → Y) :
    ∃ v : Site → Y, ∀ i, ∀ x ∈ square n, v (placeAt n i x) = b i x := by
  have ex (y : Site) : ∃ v : Y, ∀ i, ∀ x ∈ square n, placeAt n i x = y → v = b i x := by
    by_cases h : ∃ i : Grid N, ∃ x ∈ square n, placeAt n i x = y
    · obtain ⟨i,x,hx,rfl⟩ := h
      refine ⟨b i x,fun j z hz eq ↦ ?_⟩
      obtain rfl := unique_offset hz hx eq
      have d : j = i := by
        by_contra e
        exact Finset.disjoint_left.mp (tiled_apart pn e)
          (Finset.mem_image.mpr ⟨z,hz,eq⟩) (Finset.mem_image_of_mem _ hx)
      rw [d]
    exact ⟨Classical.arbitrary Y,fun i x m e ↦ (h ⟨i,x,m,e⟩).elim⟩
  choose v hv using ex
  exact ⟨v,fun i x hx ↦ hv _ i x hx rfl⟩

def Tiling (c : Cell) (d : Device) (n : ℕ) {N : ℕ} (W : Grid N → U) :=
  ∀ i, Transports c d (2*n*N) (shift (2*n) (gridPoint i)) (W i)

theorem tiling (pn : 0 < n) (p : 0 < N) (c : Cell) (d : Device) :
    ∃ W : Grid N → U, Tiling c d n W := by
  choose W h using fun i : Grid N ↦
    transport (by positivity : 0 < 2*n*N) c d (shift (2*n) (gridPoint i))
  exact ⟨W,h⟩

variable {W : Grid N → U}

theorem Tiling.regions (h : Tiling c (Carrier.device D) n W) (q : c.q ∣ 2*n)
    (sub : square n ⊆ torus (2*n*N)) (i : Grid N) {A : Finset Site} (m : A ⊆ square n) :
    Reindexes (W i) (A.sup (c.net ⊔ Carrier.net D))
      ((A.image (placeAt n i)).sup (c.net ⊔ Carrier.net D)) := by
  have b := h i
  let z := shift (2*n/c.q) (gridPoint i)
  have e : shift (2*n) (gridPoint i) = shift c.q z := by
    unfold z
    rw [← shift_mul,Nat.mul_div_cancel' q]
  unfold placeAt
  rw [e] at b ⊢
  exact b.combined (dvd_mul_of_dvd_left q _) (m.trans sub)

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

theorem Tiling.actions (h : Tiling c (Carrier.device D) n W) (pn : 0 < n) (p : 0 < N)
    (q : c.q ∣ 2*n) (sub : square n ⊆ torus (2*n*N))
    {v R : Site → G →* U}
    (hv : ∀ x, Onsite e (Carrier.net D x) (v x) ∧ Reference e (Carrier.net D x) (v x))
    (hr : ∀ x, Onsite e (c.net x ⊔ Carrier.net D x) (R x) ∧
      Reference e (c.net x ⊔ Carrier.net D x) (R x)) :
    ∃ v' R' : Site → G →* U,
      (∀ x ∈ torus (2*n*N), Onsite e (Carrier.net D x) (v' x) ∧ Reference e (Carrier.net D x) (v' x)) ∧
      (∀ x ∈ torus (2*n*N), Onsite e (c.net x ⊔ Carrier.net D x) (R' x) ∧
        Reference e (c.net x ⊔ Carrier.net D x) (R' x)) ∧
      ∀ i, ∀ x ∈ square n, v' (placeAt n i x) = (MulAut.conj (W i)).toMonoidHom.comp (v x) ∧
        R' (placeAt n i x) = (MulAut.conj (W i)).toMonoidHom.comp (R x) := by
  obtain ⟨v',a⟩ := paste pn fun i x ↦ (MulAut.conj (W i)).toMonoidHom.comp (v x)
  obtain ⟨R',b⟩ := paste pn fun i x ↦ (MulAut.conj (W i)).toMonoidHom.comp (R x)
  refine ⟨v',R',?_,?_,fun i x hx ↦ ⟨a i x hx,b i x hx⟩⟩
  · intro y hy
    obtain ⟨i,x,hx,rfl⟩ := tile_cases pn p hy
    have t := ((h i).2 x (sub hx)).2.reindexes (h i).1
    rw [a i x hx]
    exact ⟨t.onsite (hv x).1,t.reference (hv x).2⟩
  · intro y hy
    obtain ⟨i,x,hx,rfl⟩ := tile_cases pn p hy
    have t := h.regions q sub i (Finset.singleton_subset_iff.mpr hx)
    simp only [Finset.sup_singleton,Finset.image_singleton,Pi.sup_apply] at t
    rw [b i x hx]
    exact ⟨t.onsite (hr x).1,t.reference (hr x).2⟩

end Onsiteability.Face
