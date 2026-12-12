import Onsiteability.DisjointProduct

/-! # Transport the graded interior equality with the actual periodic input -/

noncomputable section
namespace Onsiteability
open scoped Classical

theorem site_product_on {G : Type} [Group G] {t : Site → Region} {A : Finset Site}
    {v : Site → G →* U} (g : Separated t)
    (h : ∀ i ∈ A, ∀ a, LocalEven (t i) (v i a)) {x : Site} (hx : x ∈ A) (a : G) :
    Cut.AgreesOn (onsiteProduct A.toList v a) (v x a) (t x) :=
  Parallel.on_one (fun _ _ _ _ e ↦ g _ _ e) (u := fun i ↦ v i a) (fun i hi ↦ h i hi a) hx

namespace Face
open Tangent Relabel

variable {n N k D : ℕ} {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G}
  {v v' : Site → G →* U} {W : Grid N → U} {X : G → U}

omit [Group G] in
theorem Tiling.covariant (h : Tiling f.cell (Carrier.device D) n W) (pn : 0 < n)
    (p : 0 < N) (q : f.cell.q ∣ 2*n) {r : ℕ}
    (v : ∀ g, raw (f.volume (2*n*N) g) = instantiate (2*n*N) (f.rule g) ∧
      ValidCircuit f.cell.net (torus (2*n*N)) (2*n*N) r (f.volume (2*n*N) g))
    (i : Grid N) (g : G) : act (W i) (f.op (2*n*N) g) = f.op (2*n*N) g := by
  have b := h i
  rw [show shift (2*n) (gridPoint i) = shift f.cell.q
    (shift (2*n/f.cell.q) (gridPoint i)) by rw [← shift_mul,Nat.mul_div_cancel' q]] at b
  exact b.covariant (by positivity) (dvd_mul_of_dvd_left q _) (v g).2 (v g).1

theorem Tiling.interior (h : Tiling f.cell (Carrier.device D) n W)
    (pn : 0 < n) (p : 0 < N) (q : f.cell.q ∣ 2*n) (sub : square n ⊆ torus (2*n*N))
    (hv : ∀ x, Onsite e (Carrier.net D x) (v x))
    (hv' : ∀ x ∈ torus (2*n*N), Onsite e (Carrier.net D x) (v' x))
    (a : ∀ i, ∀ x ∈ square n, v' (placeAt n i x) = (MulAut.conj (W i)).toMonoidHom.comp (v x))
    (b : ∀ i g, act (W i) (f.op (2*n*N) g) = f.op (2*n*N) g)
    (c : ∀ g, Cut.AgreesOn (X g) (stabilized f (2*n*N) v g)
      ((inset n k).sup (f.cell.net ⊔ Carrier.net D))) (i : Grid N) (g : G) :
    Cut.AgreesOn (act (W i) (X g)) (stabilized f (2*n*N) v' g)
      (((inset n k).image (placeAt n i)).sup (f.cell.net ⊔ Carrier.net D)) := by
  let t := f.cell.net ⊔ Carrier.net D
  have gt : Separated t := (f.cell.geometric.join (Carrier.geometric D)).separated
  let L := 2*n*N
  have v₀ (x) (hx : x ∈ torus L) := site_product_on gt (v := v)
    (fun j _ z ↦ ((hv j).1 z).mono le_sup_right) hx g
  have v₁ (x) (hx : x ∈ torus L) := site_product_on gt (v := v')
    (fun j hj z ↦ ((hv' j hj).1 z).mono le_sup_right) hx g
  have v₂ : Cut.AgreesOn (act (W i) (onsiteProduct (torus L).toList v g))
      (onsiteProduct (torus L).toList v' g) (((inset n k).image (placeAt n i)).sup t) := by
    refine Cut.AgreesOn.aggregate fun x hx ↦ ?_
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have m := inset_sub n k hy
    have r : Reindexes (W i) (t y) (t (placeAt n i y)) := by
      simpa [t] using h.regions q sub i (Finset.singleton_subset_iff.mpr m)
    intro Y hy'
    have l := v₁ _ (tile_sub pn p i (Finset.mem_image_of_mem (placeAt n i) m)) Y hy'
    rw [a i y m] at l
    exact (r.agrees (v₀ y (sub m)) _ hy').trans l.symm
  intro Y hy
  rw [(h.regions q sub i (inset_sub n k)).agrees (c g) _ hy,
    stabilized,stabilized,act_mul,b,conjugate_mul,conjugate_mul,v₂ _ hy]

end Face
end Onsiteability
