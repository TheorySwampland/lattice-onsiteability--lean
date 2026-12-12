import Onsiteability.PlaneRegisters

/-! # Move the actual tag-three projectors into the single device of the question -/

noncomputable section
namespace Onsiteability

def Resolution.evenChange {R S : Region} {I : Type} [Fintype I] {w : U}
    (p : Resolution R I) (e : IsEven w.val) (h : Carries w R S) : Resolution S I where
  P i := conjugate w (p.P i)
  mem i := h _ (p.mem i)
  even i := (Cut.preserves_even e _).trans (congrArg (conjugate w) (p.even i))
  adj i := by rw [← map_star,p.adj]
  idem i := by rw [← map_mul,p.idem]
  orthogonal i j k := by rw [← map_mul,p.orthogonal _ _ k,map_zero]
  total := by rw [← map_sum,p.total,map_one]

namespace Face
open Plaquette Density
open scoped Classical

variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {L D : ℕ} {f : Family G} {c : Cell}
  {w : U} {p : Letters e L I} {T : G → U}

abbrev bundled (L D : ℕ) (B : Type) := Bundle.single L D (Nat.card B)

omit [Fintype B] in
theorem bundled_net (c : Cell) (D : ℕ) (B : Type) {x : Site} (hx : x ∈ torus L) :
    (bundled L D B).enlarged c x = (bundled L D B).net c x := by
  rw [Blocking.enlarged,Blocking.net,ite_eq_left (show x ∈ (bundled L D B).anchor from hx)]
  simp only [bundled,Bundle.single,Finset.sup_singleton]

structure Packing (c : Cell) (D : ℕ) (B : Type) (L : ℕ) (w : U) : Prop where
  even : IsEven w.val
  fixes : ∀ X ∈ localAlg ((torus L).sup c.net), conjugate w X = X
  aux : ∀ x ∈ torus L, Reindexes w (spare D B x) ((bundled L D B).auxiliary x)
  full : ∀ x ∈ torus L, Reindexes w (recorded c D B x) ((bundled L D B).net c x)

theorem packing (c : Cell) (L : ℕ) (B : Type) [Finite B] [Nonempty B] (a : 0 < D) :
    ∃ w, Packing c D B L w := by
  obtain ⟨w,t,m,u⟩ := Bundle.global a B L c
  refine ⟨w,t,m,fun x h ↦ (u x h).1,fun x h ↦ ?_⟩
  rw [← bundled_net c D B h]
  exact (u x h).2.1

def Copies (p : Letters e L I) (w : U) {n : Site → Region} (r : ∀ x, Resolution (n x) B) :=
  ∀ x ∈ torus L, ∀ y, (r x).P y = conjugate w ((p.single x).P y)

theorem Packing.copies (h : Packing c D B L w) (p : Letters e L I) :
    ∃ r : ∀ x, Resolution ((bundled L D B).net c x) B, Copies p w r := by
  let r (x : Site) : Resolution ((bundled L D B).net c x) B :=
    if hx : x ∈ torus L then
      (p.single x).evenChange h.even (fun X m ↦ (h.full x hx).2.1 X (localAlg_mono le_sup_right m))
    else (Resolution.trivial.fibers (fun _ ↦ (1 : B))).promote bot_le
  refine ⟨r,fun x hx y ↦ ?_⟩
  rw [show r x = _ from dite_eq_left hx]
  rfl

theorem Letters.target_move (p : Letters e L I)
    (ht : ∀ g, LocalEven ((torus L).sup (balanced c D B)) (T g))
    (g : G) (i : Site) (hi : i ∈ torus L) (b : B) :
    conjugate (T g * p.action g) ((p.single i).P b) = (p.single i).P (e.rightHom g*b) := by
  rw [conjugate_mul,p.product,onsiteProduct_exact (register_geo B).separated
    (fun j _ ↦ (p.onsite j).1) (Finset.nodup_toList _) (Finset.mem_toList.mpr hi) g
    ((p.single i).mem _),p.move]
  exact (ht g).fixes (Prod.disjoint_iff.mp (register_sep c D B (torus L) (torus L)))
    (localAlg_mono (Finset.le_sup hi) ((p.single i).mem _))

end Face

end Onsiteability
