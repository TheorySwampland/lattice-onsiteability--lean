import Onsiteability.TileInterior

/-! # Simultaneous transport of the unitary, its two-sided motion and every cut -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {n r D N j k : ℕ} {c : Cell} {W : Grid N → U}
  {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G} {X : G → U}

def enlarged (c : Cell) (D : ℕ) := c.net ⊔ Carrier.net D

theorem geo (c : Cell) (D : ℕ) : Geometric (enlarged c D) :=
  c.geometric.join (Carrier.geometric D)

def rimAt (c : Cell) (D r : ℕ) (pn : 0 < n) (i : Grid N) : CircleNet :=
  (belt n (r+1) (geo c D) pn).relocated (geo c D).separated
    (p := placeAt n i) (fun _ a _ b eq ↦ unique_offset
      (Finset.mem_sdiff.mp a).1 (Finset.mem_sdiff.mp b).1 eq)

def copy (W : Grid N → U) (X : G → U) (i : Grid N) (g : G) := act (W i) (X g)

omit [Group G] in
theorem Tiling.mobile (h : Tiling c (Carrier.device D) n W) (q : c.q ∣ 2*n)
    (sub : square n ⊆ torus (2*n*N)) (x : ∀ g, Bidirectional (enlarged c D) (square n) j (X g))
    (i : Grid N) (g : G) : Mobile (enlarged c D) (tile n i) (2*n*N) j (copy W X i g) :=
  (x g).moved (geo c D) (fun _ m ↦ h.regions q sub i m) (fun _ _ t ↦ t.moved _ _)

theorem Tiling.reads (h : Tiling c (Carrier.device D) n W) (q : c.q ∣ 2*n)
    (sub : square n ⊆ torus (2*n*N)) {pn : 0 < n}
    (b : ∀ g l, (belt n (r+1) (geo c D) pn).Reads (fault X g l) (6*width r) 1)
    (i : Grid N) (g l : G) :
    (rimAt c D r pn i).Reads (fault (copy W X i) g l) (6*width r) 1 := by
  have eq : fault (copy W X i) g l = act (W i) (fault X g l) := by
    simp [fault,copy,act,mul_assoc]
  rw [eq]
  exact (b g l).relocate (geo c D).separated _ (fun _ m ↦
    h.regions q sub i (m.trans Finset.sdiff_subset))

def TileData (e : Extension G B) (f : Family G) (D j r k : ℕ) (pn : 0 < n)
    (v R : Site → G →* U) (Y : Grid N → G → U) : Prop :=
  (∀ x ∈ torus (2*n*N), Onsite e (Carrier.net D x) (v x) ∧ Reference e (Carrier.net D x) (v x)) ∧
  (∀ x ∈ torus (2*n*N), Onsite e (enlarged f.cell D x) (R x) ∧ Reference e (enlarged f.cell D x) (R x)) ∧
  ∀ i, Y i 1 = 1 ∧ Y i (parity e) = regionParity ((tile n i).sup (enlarged f.cell D)) ∧
    (∀ g, Mobile (enlarged f.cell D) (tile n i) (2*n*N) j (Y i g)) ∧
    (∀ g l, (rimAt f.cell D r pn i).Reads (fault (Y i) g l) (6*width r) 1) ∧
    ∀ g, Cut.AgreesOn (Y i g) (stabilized f (2*n*N) v g)
      (((inset n (k+1)).image (placeAt n i)).sup (enlarged f.cell D))

theorem Tiling.realize (h : Tiling f.cell (Carrier.device D) n W) (pn : 0 < n)
    (p : 0 < N) (q : f.cell.q ∣ 2*n) (sub : square n ⊆ torus (2*n*N))
    {v R : Site → G →* U}
    (hv : ∀ x, Onsite e (Carrier.net D x) (v x) ∧ Reference e (Carrier.net D x) (v x))
    (hr : ∀ x, Onsite e (enlarged f.cell D x) (R x) ∧ Reference e (enlarged f.cell D x) (R x))
    (cov : ∀ i g, act (W i) (f.op (2*n*N) g) = f.op (2*n*N) g)
    (o : X 1 = 1) (par : X (parity e) = regionParity ((square n).sup (enlarged f.cell D)))
    (x : ∀ g, Bidirectional (enlarged f.cell D) (square n) j (X g))
    (b : ∀ g l, (belt n (r+1) (geo f.cell D) pn).Reads (fault X g l) (6*width r) 1)
    (z : ∀ g, Cut.AgreesOn (X g) (stabilized f (2*n*N) v g)
      ((inset n (k+1)).sup (enlarged f.cell D))) :
    ∃ v' R' : Site → G →* U, TileData e f D j r k pn v' R' (copy W X) ∧
      ∀ i, ∀ y ∈ square n, v' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (v y) ∧
        R' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (R y) := by
  obtain ⟨v',R',a,d,m⟩ := h.actions pn p q sub hv hr
  refine ⟨v',R',⟨a,d,fun i ↦ ⟨?_,?_,h.mobile q sub x i,h.reads q sub b i,
    h.interior pn p q sub (fun y ↦ (hv y).1) (fun y hy ↦ (a y hy).1)
      (fun j y hy ↦ (m j y hy).1) cov z i⟩⟩,m⟩
  · rw [copy,o,act_one]
  · rw [copy,par]
    exact (h.regions q sub i (Finset.Subset.refl _)).2.2.2

end Onsiteability.Face
