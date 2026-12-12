import Onsiteability.PassageParity

/-! # Transport both homogeneous ends through the cutoff change of lifts -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

theorem end_disjoint (p : Passage) :
    Disjoint (p.d.endRegion p.D p.r p.c p.a) (p.d.endRegion p.D p.r p.c p.b) :=
  (p.ends (by decide : 30 ≤ 100) (by decide : 30 ≤ 100)).mono
    (p.end_le_30 p.a) (p.end_le_30 p.b)

namespace Input
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {p : Passage} {s : Section e} {f : Family G} {a : Restriction B} {i : IntervalChoice B}
  (x : p.Input s f a i) {w l r : B → U} (d : ∀ g, p.Division (w g) (l g) (r g))
  {u v : U} {b : Bit}
include x d

theorem lifted_degree (g h k : B)
    (q : EndpointPair (p.d.endRegion p.D p.r p.c p.a) (p.d.endRegion p.D p.r p.c p.b) u v)
    (eq : gamma a.disk (p.op a i) g h k = u*v)
    (deg : EndDegree (p.d.endRegion p.D p.r p.c p.a) (u*v) b) :
    EndDegree (p.region 31 p.a p.a)
      (gamma (lifts a.disk w) (lifted a.disk (p.op a i) w) g h k) b := by
  have left := localAlg_mono (p.end_le_30 p.a) q.1
  have right := localAlg_mono (p.end_le_30 p.b) q.2.1
  have sub : (a.cut.ends p.D p.r p.I).sup (a.cut.net p.D p.r f.cell) =
      p.d.endRegion p.D p.r p.c p.a ⊔ p.d.endRegion p.D p.r p.c p.b := by
    rw [x.cut,x.cell,Cut.ends,Finset.sup_union]
    rfl
  obtain ⟨L,Z⟩ := x.edge_parity g h k (d k).first (by rw [sub]; exact localAlg_mono le_sup_left q.1) left
  obtain ⟨R,_⟩ := x.edge_parity g h k (d k).last (by rw [sub]; exact localAlg_mono le_sup_right q.2.1) right
  let A := fun _ _ _ : B ↦ u
  let T := fun _ _ _ : B ↦ v
  let E := edge a.disk (p.op a i) A g h k (l k)
  let J := edge a.disk (p.op a i) T g h k (r k)
  have L₁ : p.Local 12 p.mid p.b (act (F a.disk (p.op a i) g h) (r k)) :=
    ((x.interval g h).mul (x.disk (g*h))).move (by decide) (d k).right (by decide)
  have R₁ : p.Local 12 p.a p.mid (act (H a.disk g h) (l k)) :=
    ((x.disk g).mul (x.disk h)).move (by decide) (d k).left (by decide)
  have c₁ := local_commute (show LocalEven _ _ from L₁) left
    (p.geo.separated.on_sets (p.separate (by decide : 30 ≤ 100) (by decide : 12 ≤ 100)
      (by linarith [p.pos,p.room.1] : p.a+200*p.w ≤ p.mid)
      (by linarith [p.pos,p.room.2.2] : p.b+200*p.w ≤ p.a+p.D.circumference)).symm)
  have c₂ := local_commute (show LocalEven _ _ from R₁) R
    (p.geo.separated.on_sets (p.separate (by decide : 12 ≤ 100) (by decide : 30 ≤ 100)
      (by linarith [p.pos,p.room.2.1] : p.mid+200*p.w ≤ p.b)
      (by linarith [p.pos,p.room.2.2] : p.b+200*p.w ≤ p.a+p.D.circumference)))
  have sep := p.ends (by decide : 30 ≤ 100) (by decide : 30 ≤ 100)
  have m := deg.grow_pair p.end_disjoint sep (p.end_le_30 _) (p.end_le_30 _) q rfl
  have z : EndDegree (p.region 30 p.a p.a) (E*J) b :=
    (EndDegree.left_iff sep R).mpr (Z b ((EndDegree.left_iff sep right).mp m))
  have mv := x.prefix_motion d g h
  have t : Bidirectional p.n p.d.inside _ _ := mv
  rw [lifted_gamma,(d k).eq,edge_split _ _ A T g h k eq.symm c₁ c₂.symm]
  exact z.pair_transport sep (p.ends (by decide) (by decide)) L R
    (Cut.preserves_even t.localEven.2) (mv.member (by decide) L) (mv.member (by decide) R)

end Input
end Onsiteability.Passage
