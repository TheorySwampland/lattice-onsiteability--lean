import Onsiteability.CapSelection

/-! # The two endpoints of the east degree current on the physical device -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density
open Onsiteability.Texture (Square rep reduce)
open scoped Classical
variable {p L N w r l R k j : ℕ} [NeZero N] {D : Disk} {d : Cut} {i : Square N}

theorem anchor_pair (hp : 0 < p) (hl : 0 < l) (sl : p ≤ w)
    (eq : D = disk p l w) (u : d.inside = D.sites 0) (h : D.Large (wide w)) :
    shift p (lower (-(l:ℤ))) ∈ d.capSites D (wide w) (eastArc D).start ∧
    shift p (upper l) ∈ d.capSites D (wide w) ((eastArc D).start+(eastArc D).length) := by
  subst D
  constructor
  · refine pole_cap h u (south_mark rfl hp hl) (pole_norm (.inl rfl) p) (close_grow sl ?_)
    simp [lower,south,shift,close,mul_sub]
  refine pole_cap h u (north_mark rfl hp hl) (pole_norm (.inr rfl) p) (close_grow sl ?_)
  simp [upper,north,shift,close]

theorem anchors (hp : 0 < p) (hl : 0 < l) (sl : p ≤ w)
    (big : 2*(l+1+1) < N) (per : L = p*N) (eq : D = disk p l w)
    (u : d.inside = D.sites 0) (fit : FitsDisk D L R)
    (h : D.Large (wide w)) (wa : wide w ≤ k) (wb : wide w ≤ 2*bufferNat r)
    (reach : 2*p ≤ R) (room : k+8*(2*p) ≤ 2*bufferNat r)
    (rad : 2*((2*bufferNat r:ℕ):ℝ) ≤ D.radius) (long : D.Long r (eastArc D)) :
    let T := touched L p (fun i : Square N ↦ shift p (rep i)) (d.capSites D k (eastArc D).start)
    lower (-(l:ℤ)) ∈ T.image coord ∧ upper l ∉ T.image coord := by
  obtain ⟨a,b⟩ := anchor_pair hp hl sl eq u h
  have start := Cut.cap_mono wa a
  have stop := Cut.cap_mono wb b
  have ta : d.inside ⊆ torus L := u.symm ▸ fit.subset
  have e : coord (reduce N (lower (-(l:ℤ)))) = lower (-(l:ℤ)) :=
    coord_id (box_subset big (mem_box.mpr (by simp [lower]; omega)))
  dsimp only
  constructor
  · refine Finset.mem_image.mpr ⟨_,mem_touched.mpr ⟨_,?_,start⟩,e⟩
    rw [centered_window per,e]
    exact window_self (ta (Finset.mem_inter.mp start).1) _
  intro h
  obtain ⟨i,t,c⟩ := Finset.mem_image.mp h
  obtain ⟨x,hx,z⟩ := mem_touched.mp t
  obtain ⟨m,o⟩ := Finset.mem_inter.mp z
  rw [centered_window per,c] at hx
  have t₁ := ta (Finset.mem_inter.mp stop).1
  have v := (fit.down reach).close (u ▸ m) t₁ (window_small L p _ _ hx _ (window_self t₁ p))
  exact Finset.disjoint_left.mp long.caps (Disk.cap_close o v room rad) (Finset.mem_inter.mp stop).2

end Onsiteability.Plaquette.Round
