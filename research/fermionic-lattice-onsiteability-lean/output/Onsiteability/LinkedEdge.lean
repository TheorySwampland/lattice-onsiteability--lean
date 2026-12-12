import Onsiteability.LinkedControl

/-! # Transfer each two-label primitive on the full enlarged rectangle -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

theorem around_pair (p : 2 ≤ M) (q : 2 ≤ N) (l : Grid M) (i : Grid N)
    (d : Side) (x y : B) :
    around l (pairLabel l (d.next l) x y) = around i (pairLabel i (d.next i) x y) := by
  cases d <;>
    simp [around,pairLabel,Side.next,Prod.ext_iff,Side.inc_ne p l.1,Side.inc_ne p l.2,
      Side.inc_ne q i.1,Side.inc_ne q i.2,(Side.inc_ne p l.1).symm,(Side.inc_ne p l.2).symm,
      (Side.inc_ne q i.1).symm,(Side.inc_ne q i.2).symm]

theorem edge_fov (pn : 0 < n) (p : 0 < M) {i : Grid M} {d : Side} {x : Site}
    (hw : b+a ≤ 2*n) (hx : x ∈ d.middle n b a i) : SeesFour n a i x := by
  intro l y hy e
  rcases d.faces pn p hw i hx l y hy e with h|h
  · exact Or.inl h
  cases d
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem old_fixes {c : Cell} {I : Finset Site} {x : Site} {u : U}
    (l : LocalEven (I.sup (enlarged c D)) u) (B : Type) :
    ∀ X ∈ localAlg (RegularNet.slot B 2 x), conjugate u X = X :=
  fun _ hx ↦ l.fixes (Prod.disjoint_iff.mp (Finset.disjoint_sup_left.mpr
    fun _ _ ↦ balanced_fresh c D B _ x)) hx

namespace Mesh
variable (S : Mesh s f D j r k m pn v R X M) (T : Mesh s f D j r k m pn v R X N)
variable {w : U} {i : Grid N} {x : Site} (h : Window f D B n M i w)
include h

theorem linked_full {z : Grid M → B} {y : Grid N → B}
    (hx : x ∈ torus (2*n*M)) (fov : SeesFour n (m+j) S.start x)
    (a : around S.start z = around i y) (g : B) :
    Interlaces w (S.Z g z) (T.Z g y) (balanced f.cell D B x) := by
  refine (S.linked_initial T h hx fov a g).sup ?_
  obtain ⟨l,z',hz,rfl⟩ := tile_cases pn S.positive hx
  have m : placeAt n l z' ∈ tile n l := Finset.mem_image_of_mem _ hz
  obtain ⟨o,q⟩ := links_from i (fov l _ m (Near.refl ..))
  have t := h.1.regular (window_sub pn T.large (S.on_target q m).1)
  intro X hX
  rw [old_fixes (S.initial_motion g z).localEven B _ hX,
    old_fixes (T.initial_motion g y).localEven B _ (t.2.1 _ hX)]

theorem linked_edge (d : Side) (hb : b ≤ n) (ha : m+j ≤ a) (room : a ≤ n) (u v : B) :
    Cut.AgreesOn (act w (S.F S.start (d.next S.start) u v)) (T.F i (d.next i) u v)
      ((d.middle n b a i).sup (balanced f.cell D B)) := by
  have sub := (rect_box d hb a).trans ((box_mono (by omega : 2*n ≤ 4*n)).trans
    (window_sub pn T.large))
  have s := h.1.patch T.period sub
  rw [Side.middle,F,F,edge,edge]
  refine Interlaces.moved (R := (d.rect n b a).sup (balanced f.cell D B)) ?_ s.2.2.1
  refine Interlaces.aggregate fun x hx ↦ ?_
  have own : x ∈ d.middle n b a S.start := by rw [start,middle_home pn S.large d hb]; exact hx
  have z := edge_fov pn S.positive (by omega : b+(m+j) ≤ 2*n) (Side.middle_mono ha own)
  have t := S.linked_full T h (Side.middle_sub pn S.positive _ _ _ _ own) z
    (around_pair (by have := S.large; omega) (by have := T.large; omega) S.start i d u v) u
  unfold Z at t
  exact t

end Mesh
end Onsiteability.Face
