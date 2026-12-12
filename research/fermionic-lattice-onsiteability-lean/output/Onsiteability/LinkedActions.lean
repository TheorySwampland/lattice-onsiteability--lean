import Onsiteability.LinkedFace

/-! # Stationary products and the stabilized input on a linked tile -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

namespace Mesh
variable (S : Mesh s f D j r k m pn v R X M) (T : Mesh s f D j r k m pn v R X N)
variable {w : U} {l : Grid M} {i o : Grid N} {x : Site}
  (h : Window f D B n M i w) (q : Links S.large i l o)

theorem p_at (hx : x ∈ tile n l) (g : G) :
    Cut.AgreesOn (S.P l g) (S.ref x g) (enlarged f.cell D x) := by
  rw [(S.ref_tile l).2.1]
  exact site_product_on (geo _ _).separated
    (fun y hy ↦ (S.data.2.1 y (tile_sub pn S.positive l hy)).1.1) hx g

theorem t_at (l : Grid M) (g : G) :
    Cut.AgreesOn (S.T g) (S.P l g) ((tile n l).sup (enlarged f.cell D)) := by
  rw [(S.ref_all g).1]
  have u : OnTiles (enlarged f.cell D) n (fun j ↦ S.P j g) := fun j ↦ (S.ref_tile j).1.1 g
  exact u.at_tile (geo _ _).separated pn l

theorem aux_at (hx : x ∈ torus (2*n*M)) (g : G) :
    Cut.AgreesOn (onsiteProduct (torus (2*n*M)).toList S.aux g) (S.aux x g)
      (enlarged f.cell D x) :=
  site_product_on (geo _ _).separated
    (fun y hy g ↦ ((S.data.1 y hy).1.1 g).mono le_sup_right) hx g

include q

theorem on_target (hx : x ∈ tile n l) :
    x ∈ box (4*n) ∧ placeAt n i x ∈ tile n o := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have e := q.location pn (square_box n hy)
  exact ⟨e.1,Finset.mem_image.mpr ⟨_,hy,e.2.symm⟩⟩

include h

include T in
theorem link_at (hx : x ∈ tile n l) :
    Reindexes w (enlarged f.cell D x) (enlarged f.cell D (placeAt n i x)) :=
  h.1.old S.period (window_sub pn T.large (S.on_target q hx).1)

include T in
theorem linked_tile :
    Carries w ((tile n l).sup (enlarged f.cell D)) ((tile n o).sup (enlarged f.cell D)) := by
  let R := (tile n o).sup (enlarged f.cell D)
  have v (x) (hx : x ∈ tile n l) : Carries w (enlarged f.cell D x) R :=
    fun _ m ↦ localAlg_mono (Finset.le_sup (S.on_target q hx).2) ((S.link_at T h q hx).2.1 _ m)
  intro X hx
  exact localAlg_mono (Finset.sup_le fun _ _ ↦ le_rfl)
    (Carries.aggregate (n := enlarged f.cell D) (t := fun _ ↦ R) v X hx)

theorem link_sites (hx : x ∈ tile n l) (g : G) :
    act w (S.aux x g) = T.aux (placeAt n i x) g ∧
    act w (S.ref x g) = T.ref (placeAt n i x) g := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [(q.location pn (square_box n hy)).2]
  exact S.align_sites T h q hy g

theorem link_p (g : G) :
    Interlaces w (S.P l g) (T.P o g) ((tile n l).sup (enlarged f.cell D)) := by
  refine Interlaces.aggregate fun x hx ↦ ?_
  exact (Interlaces.of_act (S.link_sites T h q hx g).2 _).replace
    (S.p_at hx g) (T.p_at (S.on_target q hx).2 g) (S.link_at T h q hx).2.1

theorem link_t (g : G) :
    Interlaces w (S.T g) (T.T g) ((tile n l).sup (enlarged f.cell D)) :=
  (S.link_p T h q g).replace (S.t_at l g) (T.t_at o g) (S.linked_tile T h q)

theorem link_input (hx : x ∈ tile n l) (g : G) :
    Interlaces w (S.A g) (T.A g) (enlarged f.cell D x) := by
  have a := tile_sub pn S.positive l hx
  have b := S.on_target q hx
  have p := (Interlaces.of_act (S.link_sites T h q hx g).1 _).replace
    (S.aux_at a g) (T.aux_at (tile_sub pn T.positive o b.2) g) (S.link_at T h q hx).2.1
  rw [(S.input g).1,(T.input g).1,stabilized,stabilized]
  refine ((h.2 g).mono (Finset.le_sup b.1)).compose p ?_
  intro X m
  rw [S.aux_at a g X m]
  exact (((S.data.1 _ a).1.1 g).mono (le_sup_right :
    Carrier.net D x ≤ enlarged f.cell D x)).ad_mem m

end Mesh
end Onsiteability.Face
