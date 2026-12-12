import Onsiteability.LinkedEdge

/-!
# One planar circuit per orientation and ordered label pair

Choose it at the home edge of a single reference grid, endpoints
included. No circuit in the target is chosen by another normal form.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

abbrev EdgeRule (B : Type) := Side → B → B → Circuit

def install (n : ℕ) (W : Grid N → U) (C : EdgeRule B)
    (d : Side) (i : Grid N) (x y : B) :=
  moveCircuit (placeAt n i) (W i) (C d x y)

omit [Group B] in
theorem install_value (n : ℕ) (W : Grid N → U) (C : EdgeRule B)
    (d : Side) (i : Grid N) (x y : B) :
    value (install n W C d i x y) = act (W i) (value (C d x y)) := move_value ..

theorem vertex_lengths (size : vertexSize b r j m ≤ n) :
    let J := radius r j m
    b ≤ n ∧ edgeMargin b J ≤ n ∧ edgeLoss b J ≤ n ∧ gateBound b J ≤ n ∧
    m+j ≤ edgeLoss b J := by
  have z := (max_le_iff.mp size).2
  let J := radius r j m
  have c : gateBound b J ≤ edgeRange b J :=
    Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (gate_ge b J))
  have a : edgeLoss b J + (edgeRange b J + (j+m+j) + edgeRange b J) ≤ n := z
  have d : b ≤ edgeMargin b J := Nat.le_add_right ..
  have l := margin_le_loss b J
  unfold J at c a d l
  exact ⟨by omega,by omega,by omega,by omega,by unfold edgeLoss edgeMargin radius; omega⟩

namespace Mesh
variable (S : Mesh s f D j r k m pn v R X M) (T : Mesh s f D j r k m pn v R X N)

def Prototype (b : ℕ) (C : EdgeRule B) :=
  let J := radius r j m
  ∀ d x y, (C d x y).length = 4 ∧
    ValidCircuit (balanced f.cell D B) (d.rect n b (edgeMargin b J)) 0 (gateBound b J) (C d x y) ∧
    Cut.AgreesOn (value (C d x y)) (S.F S.start (d.next S.start) x y)
      ((d.rect n b (edgeLoss b J)).sup (balanced f.cell D B))

theorem prototype [Finite B] (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n) :
    ∃ C, S.Prototype b C := by
  obtain ⟨hb,_,_,gate,_⟩ := vertex_lengths size
  obtain ⟨E,h⟩ := S.data.open_gates S.eqs (by have := S.large; omega) wide (max_le_iff.mp size).1
  refine ⟨fun d ↦ E d S.start,fun d x y ↦ ?_⟩
  obtain ⟨l,u,z⟩ := h d S.start x y
  have e (a) : d.middle n b a S.start = d.rect n b a := middle_home pn S.large d hb a
  rw [e] at u z
  exact ⟨l,u.unroll (rect_box d hb _) (by
    have t := window_room pn S.large gate
    omega),z⟩

theorem install_open {C : EdgeRule B} (hC : S.Prototype b C)
    (size : vertexSize b r j m ≤ n)
    {W : Grid N → U} (h : ∀ i, Window f D B n M i (W i)) :
    OpenGates s f.cell D n b (radius r j m) T.A T.T T.Y T.P (install n W C) := by
  obtain ⟨hb,_,loss,_,ma⟩ := vertex_lengths size
  intro d i x y
  obtain ⟨l,u,z⟩ := hC d x y
  have sub (a) := (rect_box d hb a).trans ((box_mono (by omega : 2*n ≤ 4*n)).trans
    (window_sub pn T.large))
  refine ⟨(move_length ..).trans l,(h i).1.circuit T.period (sub _) u,?_⟩
  rw [install_value]
  have b' := ((h i).1.patch T.period (sub _)).agrees z
  have k := S.linked_edge T (h i) d hb ma loss x y
  exact fun X hx ↦ (b' X hx).trans (k X hx)

end Mesh
end Onsiteability.Face
