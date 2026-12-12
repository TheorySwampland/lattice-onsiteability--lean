import Onsiteability.EdgeReadout

/-!
# At one vertex the residue depends only on a four-face window

The size already required to isolate the vertex suffices. No coloring
or periodicity of the chosen edge circuits is used in this lemma.
-/

noncomputable section
namespace Onsiteability

theorem Cut.AgreesOn.sandwich {u u' v v' w w' t : U} {R S T : Region}
    (l : AgreesOn u u' T) (m : AgreesOn v v' S) (r : AgreesOn w w' R)
    (p : Carries t⁻¹ R R) (q : Carries (act t w') R S) (h : Carries v' S T) :
    AgreesOn (u * v * act t w) (u' * v' * act t w') R := by
  intro X hx
  have a : conjugate (act t w) X = conjugate (act t w') X := by
    rw [conjugate_act,conjugate_act,r _ (p X hx)]
  rw [conjugate_mul,conjugate_mul,a,m _ (q X hx),l _ (h _ (q X hx)),conjugate_mul,conjugate_mul]

namespace Face
open Tangent

theorem cone_at_vertex {n N a w : ℕ} {t : Site → Region} {u : U}
    (pn : 0 < n) (p : 0 < N) (size : a+w ≤ n)
    (m : Mobile t (torus (2*n*N)) (2*n*N) w u) (i : Grid N) :
    Carries u (atVertex t n a i) (atVertex t n (a+w) i) := by
  have q := m.inv.inv_patch (corner_sub pn p a i) (C := corner n (a+w) i)
    (fun _ hx _ hy v ↦ corner_cone pn p size hx hy v)
  rwa [inv_inv] at q

theorem edgeRange_ge (b J : ℕ) : b ≤ edgeRange b J := by
  have h : b ≤ gateBound b J := by unfold gateBound; omega
  exact h.trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (gate_ge b J)))

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}
variable {a : ℕ} {pn : 0 < n} {i : Grid N} {z z' : Grid N → B}

namespace TileData

variable (h : TileData e f D j r k pn v R Y)
  (eq : GridEquations s f n D j r k m Y v R A T P)
  (pad : CommonPad e f.cell D (2*n*N) m q A T Q A' T')
  (H : OpenGates s f.cell D n b (radius r j m) A T Y P E)
  (p : 0 < N)
include h eq p

theorem initial_vertex (size : a+(m+j) ≤ n) (e : around i z = around i z') (g : B) :
    Cut.AgreesOn (initial s A T Y P g z) (initial s A T Y P g z')
      (atVertex (balanced f.cell D B) n a i) := by
  obtain ⟨_,_,am,v,_,_,tm,_,_,_,_,_,_,l,_⟩ := eq
  refine pad_agree (l g z).2.localEven (l g z').2.localEven (Cut.AgreesOn.aggregate ?_)
  intro x hx
  exact h.initial_nearby s (fun j ↦ (v j).2.2) p am tm g (corner_sub pn p a i hx)
    (around_nearby pn p size hx e)

include pad H

theorem reduced_vertex (size : vertexSize b r j m ≤ n)
    (e : around i z = around i z') (g : B) :
    Cut.AgreesOn (reduced s A' T' Y P E g z) (reduced s A' T' Y P E g z')
      (atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m)) i) := by
  let a := edgeLoss b (radius r j m)
  let w := edgeRange b (radius r j m)
  have len : a + (w + (j+m+j) + w) ≤ n := (max_le_iff.mp size).2
  have big : b ≤ w := edgeRange_ge ..
  have rm : edgeMargin b (radius r j m) ≤ n :=
    (margin_le_loss ..).trans (show a ≤ n by omega)
  have r := H.corner_read pn rm p (show a+b ≤ n by omega) (around_shift e g⁻¹)
  have l := H.corner_read pn rm p (show a+w+(j+m+j)+b ≤ n by omega) e
  have c := h.initial_vertex eq p (show a+w+(m+j) ≤ n by omega) e g
  rw [eq.after_edge pad,eq.after_edge pad]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u,_⟩ := eq
  have m' := pad.stationary (lift s g)
  have z₀ := stationary_act m' (H.physical pn rm p (g⁻¹ • z')).2
  have y := (u g z').2.extend (balanced_geo f.cell D B).separated (fun _ _ ↦ le_sup_left)
  exact l.2.sandwich c r.1
    (Carries.aggregate fun x hx ↦ m'.inv.zero_at (Finset.Subset.refl _) (corner_sub pn p a i hx))
    (cone_at_vertex pn p (show a+w ≤ n by omega) z₀ i)
    (cone_at_vertex pn p (show a+w+(j+m+j) ≤ n by omega) y i)

theorem read_vertex (size : vertexSize b r j m ≤ n)
    (e : around i z = around i z') (g : B) :
    let K := atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m)) i
    Piece.read K (reduced s A' T' Y P E g z) = Piece.read K (reduced s A' T' Y P E g z') :=
  Piece.read_eq (h.reduced_vertex eq pad H p size e g)

end TileData
end Face
end Onsiteability
