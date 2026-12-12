import Onsiteability.PassageEven

/-!
# Carry the same comparison circuit through a common collar enlargement

The angular cutoff only sees the set of sites, and the truncated
circuit acts in the old net. The extra action commutes with its value.
-/

noncomputable section
namespace Onsiteability.Passage
open Pentagon
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {p : Passage} (q : Collar p.d p.D p.r p.c)

def larger (p : Passage) (q : Collar p.d p.D p.r p.c) : Passage :=
  { p with d := q.result }

theorem grow_region (j : ℕ) (x y : ℝ) :
    p.region j x y ≤ (p.larger q).region j x y :=
  Finset.sup_mono_fun (s := p.sites j x y) fun z _ ↦ q.le_net z

omit [Group B] in
theorem same_part (C : B → Circuit) :
    (p.larger q).part C = p.part C := by
  have eq (x y : ℝ) : (p.larger q).original.slice x y = p.original.slice x y := by
    rw [show y = x + (y - x) by ring,original,original,Cut.circle_strip,Cut.circle_strip]
    rfl
  funext g
  unfold part truncated
  rw [eq]
  rfl

theorem end_le_30 (p : Passage) (x : ℝ) :
    p.d.endRegion p.D p.r p.c x ≤ p.region 30 x x :=
  (p.original_end x).trans (Finset.sup_mono (p.sites_mono (by decide) le_rfl le_rfl))

namespace Bridge
variable {a b : Restriction B} {C : B → Circuit}
  (h : p.Bridge a b C) (s : Section e) {V : G →* U}
include h

theorem grow (V : G →* U) :
    (p.larger q).Bridge (a.backed q.result s V) (b.backed q.result s V) C := by
  refine ⟨fun g ↦ q.grow_circuit (h.circuit g), fun g ↦ ?_⟩
  change b.disk g * V (lift s g) = value (C g) * (a.disk g * V (lift s g))
  rw [h.change,mul_assoc]

theorem lifted_grow (ha : a.cut = p.d) (hv : Onsite e (p.d.inside.sup q.add) V)
    (i : IntervalChoice B) :
    let A := a.backed q.result s V
    lifted A.disk ((p.larger q).op A i) ((p.larger q).part C) =
      lifted a.disk (p.op a i) (p.part C) := by
  have m (g k : B) : Commute (V (lift s g)) (p.part C k) := by
    obtain ⟨l,r,v⟩ := p.division (h.circuit k)
    have t : Bidirectional p.n p.d.inside _ (p.part C k) := v.motion
    exact (hv.1 _).commute t.localEven (Prod.disjoint_iff.mp q.disjoint.symm)
  have eq : (p.larger q).op (a.backed q.result s V) i = p.op a i := by
    funext g k
    unfold op IntervalChoice.interval
    rw [ha]
    rfl
  dsimp only
  rw [same_part q,eq]
  funext g k
  change lifted (padLift s a.disk V) _ _ _ _ = _
  rw [lifted,lifted,prefixOp,prefixOp,padLift,act_ignore (m g k)]

theorem degree_grow {f : Family G} {i t : IntervalChoice B}
    (x : p.Reading s f a i) (y : p.Reading s f b t) {χ : B → B → Bit}
    (w : ∀ g k, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) (χ g k))
    (g k : B) :
    EndDegree ((p.larger q).region 30 p.a p.a) (p.difference a b i t C g k) (χ g k) := by
  choose l r v using fun g ↦ p.division (h.circuit g)
  obtain ⟨u,z,ep,eq⟩ := h.split_difference x y v g k
  exact (w g k).grow_pair (p.ends (by decide) (by decide))
    ((p.larger q).ends (by decide) (by decide)) (grow_region q _ _ _) (grow_region q _ _ _) ep eq

end Bridge
end Onsiteability.Passage
