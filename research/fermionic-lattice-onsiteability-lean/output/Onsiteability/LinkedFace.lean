import Onsiteability.PhysicalWindow

/-! # The same face, auxiliary and reference entries under a linked translation -/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

namespace Mesh
variable (S : Mesh s f D j r k m pn v R X M) (T : Mesh s f D j r k m pn v R X N)
variable {w : U} {l : Grid M} {i o : Grid N} {x : Site}
  (h : Window f D B n M i w) (q : Links S.large i l o)

theorem at_source (l : Grid M) (hx : x ∈ square n) :
    Reindexes (S.W l) (enlarged f.cell D x) (enlarged f.cell D (placeAt n l x)) := by
  have z := S.tiling.regions S.period S.sub l (Finset.singleton_subset_iff.mpr hx)
  simp only [Finset.sup_singleton,Finset.image_singleton] at z
  exact z

theorem base_member (l : Grid M) (hx : x ∈ square n) {u : U}
    (a : (act (S.W l) u).val ∈ localAlg (enlarged f.cell D (placeAt n l x))) :
    u.val ∈ localAlg (enlarged f.cell D x) := by
  have z := (S.at_source l hx).2.2.1 _ a
  rwa [act_val,← conjugate_mul,inv_mul_cancel,conjugate_one] at z

include h q

theorem align_at (hx : x ∈ square n) :
    Cut.AgreesOn (w * S.W l) (T.W o) (enlarged f.cell D x) := by
  have r := q.location pn (square_box n hx)
  have a := h.1.1.2 _ (window_sub pn T.large r.1)
  change Moves w _ 0 _ (placeAt n i _) ∧ Moves w _ 1 _ (placeAt n i _) at a
  rw [r.2,place_device S.period] at a
  have b := (S.tiling l).2 x (S.sub hx)
  have c := (T.tiling o).2 x (T.sub hx)
  exact ((a.1.after b.1).same c.1).sup ((a.2.after b.2).same c.2)

theorem align_copy (g : G) : act w (S.Y l g) = T.Y o g := by
  rw [Y,Y,copy,copy,act_act]
  have a := Cut.AgreesOn.aggregate (A := square n) (t := enlarged f.cell D)
    (fun _ hx ↦ S.align_at T h q hx)
  exact Subtype.ext (a _ (S.template g))

theorem align_sites (hx : x ∈ square n) (g : G) :
    act w (S.aux (placeAt n l x) g) = T.aux (placeAt n o x) g ∧
    act w (S.ref (placeAt n l x) g) = T.ref (placeAt n o x) g := by
  have d := tile_sub pn S.positive l (Finset.mem_image_of_mem (placeAt n l) hx)
  have v' : LocalEven (enlarged f.cell D (placeAt n l x)) (S.aux (placeAt n l x) g) :=
    ((S.data.1 _ d).1.1 g).mono le_sup_right
  have r := (S.data.2.1 _ d).1.1 g
  obtain ⟨a,b⟩ := S.placement l x hx
  obtain ⟨c,d'⟩ := T.placement o x hx
  rw [a] at v'
  rw [b] at r
  rw [a,b,c,d']
  have t (u : U) (m : LocalEven (enlarged f.cell D (placeAt n l x)) (act (S.W l) u)) :
      act w (act (S.W l) u) = act (T.W o) u := by
    rw [act_act]
    exact Subtype.ext (S.align_at T h q hx _ (S.base_member l hx m.1))
  exact ⟨t (v x g) v',t (R x g) r⟩

end Mesh
end Onsiteability.Face
