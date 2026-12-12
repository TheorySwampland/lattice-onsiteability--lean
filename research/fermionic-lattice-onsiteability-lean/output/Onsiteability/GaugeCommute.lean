import Onsiteability.GaugePair

/-! # Removing the opposite adjustment from the left reassociations -/

noncomputable section
namespace Onsiteability

variable {D : Disk} {I : Arc} {r m j : ℕ} {d : Cut} {c : Cell} {u v x y : U} {t : ℝ}

theorem Bidirectional.end_transport (hd : D.Large r)
    (p : Bidirectional (d.net D r c) d.inside m u) (h : m ≤ 11*(r*r))
    (q : LocalEven (d.endRegion D r c t) v) :
    LocalEven (d.endpoint D r c t) (Onsiteability.act u v) := by
  have b := bufferNat_step r
  have := bufferNat_le r
  exact p.at_cap (d.geometric c D r) q (by omega) hd.cap_room

theorem Bidirectional.short_cross (hd : D.Large r) (hI : D.Long r I)
    (p : Bidirectional (d.net D r c) d.inside m u) (h : m ≤ 11*(r*r))
    (q : Bidirectional (d.net D r c) d.inside j v) (z : j ≤ 11*(r*r))
    (a : LocalEven (d.shortRegion c hd (I.start+I.length)) x)
    (b : LocalEven (d.shortRegion c hd I.start) y) :
    Commute (Onsiteability.act u x) (Onsiteability.act v y) :=
  (p.short_transport hd h a).commute (q.short_transport hd z b)
    (Prod.disjoint_iff.mp (d.separate_endpoints c hI).symm)

namespace IntervalChoice
variable {B : Type} {a : Restriction B} {i : IntervalChoice B}

theorem Factors.short_at_first (hf : i.Factors a D r I c)
    (hd : D.Large r) (hI : D.Long r I)
    (p : Bidirectional (a.cut.net D r c) a.cut.inside j v) (z : j ≤ 10*(r*r))
    (b : LocalEven (a.cut.shortRegion c hd (I.start+I.length)) x) (g h : B) :
    Commute x (act v (i.leftPart g h)) := by
  have geo := a.cut.geometric c D r
  have t := p.transport geo Finset.inter_subset_left (hf.2.2 g h).2.1.local_value
  have e := a.cut.short_far_first c hd hI hf.2.1 (by omega : j+0 ≤ 10*(r*r))
  have v' := b.mono (Finset.sup_mono (patch_base (a.cut.short_subset c hd _) 0))
  exact v'.commute t (geo.separated.on_sets e.symm)

theorem Factors.short_at_last (hf : i.Factors a D r I c)
    (hd : D.Large r) (hI : D.Long r I)
    (p : Bidirectional (a.cut.net D r c) a.cut.inside m u)
    (q : Bidirectional (a.cut.net D r c) a.cut.inside j v) (z : j+m ≤ 10*(r*r))
    (b : LocalEven (a.cut.shortRegion c hd I.start) x) (g h : B) :
    Commute (act u (value (i.last g h))) (act v x) := by
  have geo := a.cut.geometric c D r
  have t := p.transport geo Finset.inter_subset_left (hf.2.2 g h).2.2.1.local_value
  have e := a.cut.short_far_last c hd hI hf.1 z
  exact t.commute (q.transport geo (a.cut.short_subset c hd _) b) (geo.separated.on_sets e.symm)

theorem Factors.corrected_product (hf : i.Factors a D r I c)
    (hd : D.Large r) (hI : D.Long r I) (g h : B)
    (b : LocalEven (a.cut.shortRegion c hd (I.start+I.length)) y) :
    x * y * i.interval a D r I g h = x * i.leftPart g h * (y * value (i.last g h)) := by
  have m := Bidirectional.identity (A := a.cut.inside) (a.cut.geometric c D r)
  have t := hf.short_at_first hd hI m (Nat.zero_le _) b g h
  rw [one_act] at t
  rw [(hf.2.2 g h).2.2.2,interchange t]

end IntervalChoice
end Onsiteability
