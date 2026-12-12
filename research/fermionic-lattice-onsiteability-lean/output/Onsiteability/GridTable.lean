import Onsiteability.EdgeRectangle

/-!
# Equations (8)–(10) at fixed labels on the whole torus

The two-label primitive is still a torus operator. Its action agrees
on the stated rectangle. Local implementation on an open chain is a
further problem.
-/

noncomputable section
namespace Onsiteability
open Tangent Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {N n D j k r m : ℕ} {pn : 0 < n}

def Face.GridEquations (s : Section e) (f : Family G) (n D j r k m : ℕ)
    (Y : Grid N → G → U) (v R : Site → G →* U) (A T : G →* U) (P : Grid N → G →* U) : Prop :=
  let t := enlarged f.cell D
  let L := 2*n*N
  let U := (torus L).sup t
  let C := control s Y P
  let Z := initial s A T Y P
  let F := edge s A T Y P
  Onsite e U A ∧ (∀ g, A g = stabilized f L v g) ∧ (∀ g, Mobile t (torus L) L m (A g)) ∧
  (∀ i, Onsite e ((tile n i).sup t) (P i) ∧
    (∀ a, P i a = onsiteProduct (tile n i).toList R a) ∧ ∀ a, Mobile t (tile n i) L 0 (P i a)) ∧
  Onsite e U T ∧ (∀ g, T g = across (fun i ↦ P i g)) ∧ (∀ g, Mobile t (torus L) L 0 (T g)) ∧
  (∀ g, LocalEven ((strip n N (k+1+j)).sup t) (error A Y g) ∧
    Mobile t (torus L) L (m+j) (error A Y g)) ∧
  (∀ g h, LocalEven ((strip n N (r+1)).sup t) (fault (faces Y) g h)) ∧
  (∀ z, Mobile t (torus L) L j (C z)) ∧
  (∀ g z, Z (e.rightHom g) z = (C z)⁻¹ * A g * C ((e.rightHom g)⁻¹ • z) * (T g)⁻¹) ∧
  (∀ g z, Z (e.rightHom g) z = act (C z)⁻¹
    (error A Y g * sliceFault s Y g ((e.rightHom g)⁻¹ • z))) ∧
  (∀ g h z, Z (g*h) z = Z g z * act (T (lift s g)) (Z h (g⁻¹ • z))) ∧
  (∀ g z, LocalEven ((strip n N (gridWidth r k j)).sup t) (Z g z) ∧
    Mobile t (torus L) L (j+m+j) (Z g z)) ∧
  ∀ (d : Side) (i : Grid N) (w : ℕ), w+(m+j) ≤ 2*n → ∀ g z,
    let l := d.next i
    Cut.AgreesOn (Z g z * act (T (lift s g)) (F i l (g⁻¹*z i) (g⁻¹*z l)))
      (F i l (z i) (z l)) ((d.middle n w (m+j) i).sup t)

theorem Face.TileData.grid_equations (s : Section e)
    {Y : Grid N → G → U} {v R : Site → G →* U} {F : G →* U}
    (h : TileData e f D j r k pn v R Y) (u : KernelLaw e Y) (p : 0 < N)
    (hf : Onsite e ((torus (2*n*N)).sup f.cell.net) F)
    (a : ∀ g, F g = f.op (2*n*N) g ∧ ValidCircuit f.cell.net (torus (2*n*N)) (2*n*N) m
      (f.volume (2*n*N) g)) :
    ∃ (A T : G →* U) (P : Grid N → G →* U), GridEquations s f n D j r k (m*m) Y v R A T P := by
  obtain ⟨A,l,eq,am⟩ := input_action hf a (fun i hi ↦ (h.1 i hi).1)
  obtain ⟨P,T,b,t,pr,tm⟩ := reference_action pn p (geo f.cell D).separated
    (fun i hi ↦ (h.2.1 i hi).1)
  have o (i) := (b i).1
  have q (i) := (b i).2.2
  refine ⟨A,T,P,l,eq,am,b,t,pr,tm,fun g ↦ ⟨h.error_local p l eq g,h.error_motion p am g⟩,
    h.defect_local,h.control_motion s p q,h.initial_value s p o l t,h.initial_grid s p o l t u pr,
    h.initial_mul s p o l t,fun g z ↦ ⟨h.initial_local s p o q l t u pr eq g z,
      h.initial_motion s p q am tm g z⟩,fun d i w hw g z ↦ ?_⟩
  exact h.edge_law s p q am tm l t o g z (d.middle_sub pn p i w (m*m+j))
    (fun _ hx ↦ d.faces pn p hw i hx)

def GridTable (s : Section e) (f : Family G) : Prop :=
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ n ≥ J, ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ), ∀ N ≥ a, 0 < N →
      ∃ (W : Grid N → U) (v' R' : Site → G →* U) (A T : G →* U) (P : Grid N → G →* U),
        Tiling f.cell (Carrier.device D) n W ∧
        TileData e f D j r k pn v' R' (Face.copy W X) ∧ KernelLaw e (Face.copy W X) ∧
        (∀ i, ∀ y ∈ square n, v' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (v y) ∧
          R' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (R y)) ∧
        GridEquations s f n D j r k m (Face.copy W X) v' R' A T P

theorem TiledTable.grid_table (h : TiledTable e f) (s : Section e) : GridTable s f := by
  obtain ⟨D,j,r,k,m,J,d,a⟩ := h
  refine ⟨D,j,r,k,m*m,J,d,fun n hn pn q ↦ ?_⟩
  obtain ⟨v,R,X,b,H⟩ := a n hn pn q
  refine ⟨v,R,X,b,fun N hN p ↦ ?_⟩
  obtain ⟨F,W,v',R',l,y,t,data,u,c⟩ := H N hN p
  obtain ⟨A,T,P,z⟩ := data.grid_equations s u p l y
  exact ⟨W,v',R',A,T,P,t,data,u,c,z⟩

theorem Vanishing.grid_table [Finite B] (z : Vanishing s f) (he : Central e)
    (h : Admissible e f) : GridTable s f := (z.tiled_table he h).grid_table s

end Onsiteability
