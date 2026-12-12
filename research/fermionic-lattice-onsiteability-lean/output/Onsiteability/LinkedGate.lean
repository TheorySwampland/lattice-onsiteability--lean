import Onsiteability.GridSetup

/-!
# Comparing an installed gate with the corresponding translated gate

The two routes from the planar list agree on every register actually
present in the list, so the operator equality includes its phase.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

variable {M N n a b : ℕ} {p : 6 ≤ M} {i k : Grid N} {l : Grid M} {x : Site}
variable {c : Cell} {D : ℕ} {B : Type} {u v w : U}

theorem Side.twice_ne (m : 6 ≤ N) (j : Fin N) : inc (inc j) ≠ j := by
  intro e
  obtain ⟨s,a⟩ := inc_eq j
  obtain ⟨t,b⟩ := inc_eq (inc j)
  rw [e] at b
  have d : (N:ℤ) ∣ 2 := ⟨s+t,by rw [mul_add]; omega⟩
  have := Int.le_of_dvd (by decide) d
  omega

namespace Links

theorem paint_next (h : Links p i l k) (r : 6 ≤ N) (q : Quad B) (d : Side) :
    paint (home p) q (d.next l) = paint i q (d.next k) := by
  have a (x : Fin M) := (Side.inc_ne (by omega : 2 ≤ M) x).symm
  have b (x : Fin N) := (Side.inc_ne (by omega : 2 ≤ N) x).symm
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases d <;> simp [paint,Side.next,a,b,Side.twice_ne p,Side.twice_ne r]

theorem arena (h : Links p i l k) (pn : 0 < n) (d : Side) (hb : b ≤ n) (a : ℕ) :
    (d.middle n b a l).image (placeAt n i) = d.middle n b a k := by
  rw [Side.middle,Side.middle,Finset.image_image]
  exact Finset.image_congr fun _ hx ↦ (h.location pn (rect_box d hb a hx)).2

theorem paths (h : Links p i l k) (pn : 0 < n) (r : 6 ≤ N) (q : c.q ∣ 2*n)
    (s : FullShift c D B n l u) (m : FullShift c D B n i w) (t : FullShift c D B n k v)
    (hx : x ∈ box (2*n)) :
    Cut.AgreesOn (w*u) v (balanced c D B x) := by
  have a := h.location pn hx
  have z := m.1.2 _ (window_sub pn r a.1)
  change Moves w _ 0 _ (placeAt n i _) ∧ Moves w _ 1 _ (placeAt n i _) at z
  rw [a.2,place_device q] at z
  have y := m.2 _ (window_sub pn r a.1)
  rw [a.2] at y
  have b := box_mono (show 2*n ≤ 4*n by omega) hx
  have hl := window_sub pn p b
  have hr := window_sub pn r b
  have l' := s.1.2 x hl
  have k' := t.1.2 x hr
  refine (((z.1.after l'.1).same k'.1).sup ((z.2.after l'.2).same k'.2)).sup ?_
  rw [RegularNet.asDevice]
  exact (y.after (s.2 x hl)).same (t.2 x hr)

end Links

namespace Setup

variable {G : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {j r K m : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r K m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable (H : Setup S q b C M) (L : Setup S q b C N)

theorem linked_gate (size : vertexSize b r j m ≤ n) (a : Links S.large i l k) (d : Side)
    (z : Quad B) :
    act (L.W i) (value (select H.gates (paint S.start z) (d,l))) =
      value (select L.gates (paint i z) (d,k)) := by
  have b' := (vertex_lengths size).1
  have e := a.label ((around_paint (by have := S.large; omega) S.start z).trans
    (around_paint (by have := L.mesh.large; omega) i z).symm)
  have en : paint S.start z (d.next l) = paint i z (d.next k) := a.paint_next L.mesh.large z d
  simp only [select,gates,install_value,act_act,e,en]
  have mem := ((H.installed.2.1 d (paint i z k) (paint i z (d.next k))).2.1).local_value
  have h := Cut.AgreesOn.aggregate (A := d.rect n b (edgeMargin b (radius r j m)))
    (t := balanced f.cell D B) (fun x hx ↦ a.paths pn L.mesh.large S.period
      (H.window l).1 (L.window i).1 (L.window k).1 (rect_box d b' _ hx))
  exact Subtype.ext (h _ mem.1)

end Setup
end Onsiteability.Face
