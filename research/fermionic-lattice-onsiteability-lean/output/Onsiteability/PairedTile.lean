import Onsiteability.TileProduct

/-! # One coordinate map for the physical, carrier and edge factors of a tile -/

noncomputable section
namespace Onsiteability.Face.Reset
open Tangent Relabel

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {w : U} {i : Grid M} {o : Grid N} {c : Cell}

def Paired (c : Cell) (D : ℕ) (B : Type) (n : ℕ) (i : Grid M) (o : Grid N) (w : U) :=
  ∀ x ∈ box (2*n),
    Moves w (c.device x) 0 (placeAt n i x) (placeAt n o x) ∧
    Moves w (Carrier.device D) 1 (placeAt n i x) (placeAt n o x) ∧
    Moves w (regularDevice B) 2 (placeAt n i x) (placeAt n o x)

namespace Paired
variable {p t : U}

omit [Group B] in
theorem agrees (h : Paired c D B n i o w)
    (l : Transports c (Carrier.device D) (2*n*M) (shift (2*n) (gridPoint i)) p)
    (y : Transports c (Carrier.device D) (2*n*N) (shift (2*n) (gridPoint o)) t)
    (b : box (2*n) ⊆ torus (2*n*M)) (k : box (2*n) ⊆ torus (2*n*N)) :
    Cut.AgreesOn (w*p) t ((box (2*n)).sup (enlarged c D)) := by
  refine Cut.AgreesOn.aggregate (fun x hx ↦ ?_)
  obtain ⟨a,v,_⟩ := h x hx
  obtain ⟨r,s⟩ := l.2 x (b hx)
  obtain ⟨g,m⟩ := y.2 x (k hx)
  exact ((a.after r).same g).sup ((v.after s).same m)

omit [Group B] in
theorem balanced_agrees (h : Paired c D B n i o w)
    (l : FullShift c D B n i p) (y : FullShift c D B n o t)
    (b : box (2*n) ⊆ torus (2*n*M)) (k : box (2*n) ⊆ torus (2*n*N)) :
    Cut.AgreesOn (w*p) t ((box (2*n)).sup (balanced c D B)) := by
  rw [balanced,Finset.sup_sup]
  refine (h.agrees l.1 y.1 b k).sup (Cut.AgreesOn.aggregate (fun x hx ↦ ?_))
  rw [RegularNet.asDevice]
  exact ((h x hx).2.2.after (l.2 x (b hx))).same (y.2 x (k hx))

variable {P : Mesh s f D j r k m pn v R X M} {T : Mesh s f D j r k m pn v R X N}

theorem sub (P : Mesh s f D j r k m pn v R X M) : box (2*n) ⊆ torus (2*n*M) :=
  (box_mono (show 2*n ≤ 4*n by omega)).trans (window_sub pn P.large)

theorem on_tile (h : Paired f.cell D B n i o w)
    (P : Mesh s f D j r k m pn v R X M) (T : Mesh s f D j r k m pn v R X N)
    {z : U} (l : z.val ∈ localAlg ((square n).sup (enlarged f.cell D))) :
    act w (act (P.W i) z) = act (T.W o) z := by
  rw [act_act]
  exact Subtype.ext (h.agrees (P.tiling i) (T.tiling o) (sub P) (sub T) _
    (localAlg_mono (Finset.sup_mono (square_box n)) l))

theorem choice (h : Paired f.cell D B n i o w) (P : Mesh s f D j r k m pn v R X M)
    (T : Mesh s f D j r k m pn v R X N) {x : Grid M → B} {y : Grid N → B} (l : x i = y o) :
    act w (pick s P.Y P.P x i) = pick s T.Y T.P y o := by
  rw [pick,pick,l,tile_ref,tile_ref,act_mul,Pentagon.act_inv,Mesh.Y,Mesh.Y,copy,copy,
    h.on_tile P T (P.template _),h.on_tile P T (template_ref P _)]

theorem carrier (h : Paired f.cell D B n i o w) (P : Mesh s f D j r k m pn v R X M)
    (T : Mesh s f D j r k m pn v R X N) {x : Site} (hx : x ∈ square n) (g : G) :
    act w (P.aux (placeAt n i x) g) = T.aux (placeAt n o x) g := by
  have d := tile_sub pn P.positive i (Finset.mem_image_of_mem (placeAt n i) hx)
  have l : LocalEven (enlarged f.cell D (placeAt n i x)) (P.aux (placeAt n i x) g) :=
    ((P.data.1 _ d).1.1 g).mono le_sup_right
  rw [(P.placement i x hx).1] at l ⊢
  rw [(T.placement o x hx).1]
  exact h.on_tile P T (localAlg_mono (Finset.le_sup hx) (P.base_member i hx (u := v x g) l.1))

end Paired
end Onsiteability.Face.Reset
