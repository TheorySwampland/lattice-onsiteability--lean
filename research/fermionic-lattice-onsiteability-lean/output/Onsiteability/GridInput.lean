import Onsiteability.GridProduct

/-! # The enlarged input and its reference are honest full-parity actions -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G}
  {v : Site → G →* U} {X F : G →* U} {A : Finset Site} {t : Site → Region}
  {D m n N L : ℕ}

theorem product_motion (g : Separated t) (h : ∀ x ∈ A, ∀ a, LocalEven (t x) (v x a))
    (p : ∀ a, X a = onsiteProduct A.toList v a) (a : G) :
    Mobile t A L 0 (X a) := by
  have l : LocalEven (A.sup t) (X a) := by
    rw [p]
    exact Parallel.local_over (u := fun i ↦ v i a) fun i hi ↦ h i hi a
  have w (b : G) (i : Site) (hi : i ∈ A) : Carries (X b) (t i) (t i) := by
    intro Y hY
    rw [p,site_product_on g h hi b _ hY]
    exact (h i hi b).ad_mem hY
  exact Mobile.of_stationary l (w a) (by rw [← map_inv]; exact w _)

namespace Face
open Tangent

theorem input_action (h : Onsite e ((torus L).sup f.cell.net) F)
    (a : ∀ g, F g = f.op L g ∧ ValidCircuit f.cell.net (torus L) L m (f.volume L g))
    (b : ∀ i ∈ torus L, Onsite e (Carrier.net D i) (v i)) :
    ∃ X : G →* U, Onsite e ((torus L).sup (enlarged f.cell D)) X ∧
      (∀ g, X g = stabilized f L v g) ∧
      ∀ g, Mobile (enlarged f.cell D) (torus L) L (m*m) (X g) := by
  have c := Carrier.geometric D
  obtain ⟨V,t,p⟩ := assemble_finset (fun i _ j _ ↦ c.separated i j) b
  have gt := (geo f.cell D).separated
  have k := onsite_pair h t (Carrier.sep D f.cell (torus L) (torus L))
  rw [← Finset.sup_sup] at k
  refine ⟨_,k,fun g ↦ ?_,fun g ↦ ?_⟩
  · change F g * V g = _
    rw [(a g).1,p]
    rfl
  have w : Mobile (enlarged f.cell D) (torus L) L 0 (V g) :=
    product_motion gt (fun i hi y ↦ ((b i hi).1 y).mono le_sup_right) p g
  have z : Mobile (enlarged f.cell D) (torus L) L (m*m) (F g) := by
    rw [(a g).1]
    exact ((a g).2.grow (fun i _ ↦ le_sup_left)).mobile gt
  exact z.mul w

theorem reference_action (pn : 0 < n) (p : 0 < N) (g : Separated t)
    (h : ∀ i ∈ torus (2*n*N), Onsite e (t i) (v i)) :
    ∃ (V : Grid N → G →* U) (R : G →* U),
      (∀ i, Onsite e ((tile n i).sup t) (V i) ∧
        (∀ a, V i a = onsiteProduct (tile n i).toList v a) ∧
        ∀ a, Mobile t (tile n i) (2*n*N) 0 (V i a)) ∧
      Onsite e ((torus (2*n*N)).sup t) R ∧ (∀ a, R a = across (fun i ↦ V i a)) ∧
      ∀ a, Mobile t (torus (2*n*N)) (2*n*N) 0 (R a) := by
  choose V b q using fun i : Grid N ↦ assemble_finset
    (fun x _ y _ ↦ g x y) (fun j hj ↦ h j (tile_sub pn p i hj))
  obtain ⟨R,a,m⟩ := assemble_finset (tile_disjoint g pn) (fun i _ ↦ b i)
  rw [tiled_region pn p] at a
  have z (i : Grid N) (x : G) : Mobile t (tile n i) (2*n*N) 0 (V i x) :=
    product_motion g (fun j hj ↦ (h j (tile_sub pn p i hj)).1) (q i) x
  refine ⟨V,R,fun i ↦ ⟨b i,q i,z i⟩,a,m,fun x ↦ ?_⟩
  rw [m]
  exact across_motion g pn p (u := fun i ↦ V i x) (fun i ↦ z i x)

end Face
end Onsiteability
