import Onsiteability.LinkedReference

/-! # The entire vertex automorphism is a translate of one four-label action -/

noncomputable section
namespace Onsiteability

theorem Interlaces.act_on {R S : Region} {t v u x w : U}
    (l : Interlaces w t v S) (a : Interlaces w u x R) (r : Interlaces w t v R)
    (p : Carries t⁻¹ R R) (q : Carries u R S) : Interlaces w (act t u) (act v x) R := by
  intro X hx
  rw [conjugate_act,conjugate_act,l _ (q _ (p _ hx)),a _ (p _ hx),r.inv p X hx]

namespace Face
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

namespace Setup
variable (H : Setup S q b C M) (L : Setup S q b C N)

theorem linked_twist (hq : RegularCopy e q) (size : vertexSize b r j m ≤ n)
    (room : a + edgeRange b (radius r j m) ≤ n) (i : Grid N) (g : G) (z : Quad B) :
    Interlaces (L.W i) (act (H.T g) (H.secondGate (paint S.start z)))
      (act (L.T g) (L.secondGate (paint i z))) (atVertex (balanced f.cell D B) n a S.start) := by
  have e := edgeRange_ge b (radius r j m)
  have v := H.linked_second L size (by omega : a+b ≤ n) i z
  have u := (H.open_gates.physical pn (vertex_lengths size).2.1 H.mesh.positive (paint S.start z)).2
  refine (H.linked_reference L hq room i g).act_on v.1
    (H.linked_reference L hq (by omega) i g) ?_
    (cone_at_vertex pn H.mesh.positive room u S.start)
  rw [← map_inv]
  exact H.stationary a S.start g⁻¹

theorem residue_eq (g : B) (z : Grid N → B) :
    L.residue g z = (L.secondGate z)⁻¹ * L.mesh.Z g z *
      act (L.T (lift s g)) (L.secondGate (g⁻¹ • z)) :=
  L.mesh.eqs.after_edge L.pad L.gates g z

theorem linked_residue (hq : RegularCopy e q) (size : vertexSize b r j m ≤ n)
    (i : Grid N) (g : B) (z : Quad B) :
    Interlaces (L.W i) (H.residue g (paint S.start z)) (L.residue g (paint i z))
      (atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m)) S.start) := by
  let J := radius r j m
  let a := edgeLoss b J
  let w := edgeRange b J
  have len : a + (w + (j+m+j) + w) ≤ n := (max_le_iff.mp size).2
  have big : b ≤ w := edgeRange_ge ..
  have rm : edgeMargin b J ≤ n := (vertex_lengths size).2.1
  have a₁ := H.linked_twist L hq size (show a + w ≤ n by omega) i (lift s g) (rotate g⁻¹ z)
  have a₂ := H.linked_first L (show a+w+(m+j) ≤ n by omega) i g z
  have a₃ := (H.linked_second L size (show a+w+(j+m+j)+b ≤ n by omega) i z).2
  have t := H.pad.stationary (lift s g)
  have r := (H.open_gates.physical pn rm H.mesh.positive (paint S.start (rotate g⁻¹ z))).2
  have y := (H.mesh.initial_motion g (paint S.start z)).extend
    (balanced_geo f.cell D B).separated (fun _ _ ↦ le_sup_left)
  have c := cone_at_vertex pn H.mesh.positive (show a+w ≤ n by omega) (stationary_act t r) S.start
  have d := cone_at_vertex pn H.mesh.positive (show a+w+(j+m+j) ≤ n by omega) y S.start
  rw [H.residue_eq,L.residue_eq,paint_smul,paint_smul]
  exact (a₃.compose a₂ d).compose a₁ c

theorem moved_vertex (hq : RegularCopy e q) (size : vertexSize b r j m ≤ n)
    (i : Grid N) (g : B) (z : Quad B) :
    Cut.AgreesOn (act (L.W i) (H.residue g (paint S.start z))) (L.residue g (paint i z))
      (atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m)) i) :=
  (H.linked_residue L hq size i g z).moved (L.corner_index (vertex_lengths size).2.2.1 i).2.2.1

end Setup
end Face
end Onsiteability
