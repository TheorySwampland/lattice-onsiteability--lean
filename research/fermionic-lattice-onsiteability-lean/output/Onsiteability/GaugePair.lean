import Onsiteability.GaugeRatio
import Onsiteability.ShortDifference
import Onsiteability.PhaseAmbiguity

/-!
# Equation (15) for even changes on opposite ends

Reconstruct both factors of the new associator. The scalar relating
the prescribed new factors to these computed ones is then forced.
-/

noncomputable section
namespace Onsiteability

variable {D : Disk} {I : Arc} {r m : ℕ} {d : Cut} {c : Cell} {u v w : U} {t : ℝ}

theorem Bidirectional.short_transport (hd : D.Large r)
    (p : Bidirectional (d.net D r c) d.inside m u) (h : m ≤ 11*(r*r))
    (q : LocalEven (d.shortRegion c hd t) v) :
    LocalEven (d.endpoint D r c t) (Onsiteability.act u v) := by
  have b := bufferNat_step r
  exact p.at_cap (d.geometric c D r) (q.mono (d.short_le_cap c hd t)) (by omega) hd.cap_room

theorem Bidirectional.short_pair (hd : D.Large r)
    (p : Bidirectional (d.net D r c) d.inside m u) (h : m ≤ 11*(r*r))
    (q : LocalEven (d.shortRegion c hd I.start) v)
    (a : LocalEven (d.shortRegion c hd (I.start+I.length)) w) :
    SeparatedProduct (d.endpoint D r c I.start) (d.endpoint D r c (I.start+I.length))
      (Onsiteability.act u (v*w)) (Onsiteability.act u v) (Onsiteability.act u w) :=
  ⟨p.short_transport hd h q,p.short_transport hd h a,act_mul _ _ _⟩

namespace IntervalChoice
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {a b : Restriction B} {i j : IntervalChoice B} {P Q : B → B → U}

theorem gauge_pair (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell)
    (p : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd I.start) (P g h))
    (q : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd (I.start+I.length)) (Q g h))
    (g h k : B) :
    let O := i.interval a D r I
    SeparatedProduct (a.cut.endpoint D r F.cell I.start) (a.cut.endpoint D r F.cell (I.start+I.length))
      (gamma a.disk (adjusted O (fun x y ↦ P x y * Q x y)) g h k)
      (redefine a.disk O i.gammaL P g h k) (redefine a.disk O i.gammaR Q g h k) := by
  let L := a.cut.endpoint D r F.cell I.start
  let R := a.cut.endpoint D r F.cell (I.start+I.length)
  have sep := a.cut.separate_endpoints F.cell hI
  have geo := a.cut.geometric F.cell D r
  have first : SeparatedProduct L R (P g h * Q g h) (P g h) (Q g h) :=
    .pair ((p g h).mono ((a.cut.short_le_cap F.cell hd _).trans (a.cut.capRegion_le D r F.cell _)))
      ((q g h).mono ((a.cut.short_le_cap F.cell hd _).trans (a.cut.capRegion_le D r F.cell _)))
  have second := (hf.interval_range g h).short_pair hd (by omega) (p (g*h) k) (q (g*h) k)
  have z := (ha.2 g).1.both
  have third := z.short_pair hd (by omega) (p h k) (q h k)
  have fourth := (z.act (hf.interval_range h k) geo).short_pair hd (by omega) (p g (h*k)) (q g (h*k))
  dsimp only
  rw [show adjusted (i.interval a D r I) (fun x y ↦ P x y * Q x y) =
      fun x y ↦ (P x y * Q x y) * i.interval a D r I x y by rfl]
  rw [gamma_change a.disk (i.interval a D r I) (fun x y ↦ P x y * Q x y)]
  exact ((first.mul sep second).mul sep (hg.pair hd g h k)).mul sep
    ((third.mul sep fourth).inv sep)

theorem gauge_phase (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (hg' : j.EvenAssociators b D r I F.cell)
    (p : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd I.start) (P g h))
    (q : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd (I.start+I.length)) (Q g h))
    (eq : j.interval b D r I = adjusted (i.interval a D r I) (fun x y ↦ P x y * Q x y)) :
    let Γ := redefine a.disk (i.interval a D r I) i.gammaL P
    ∃ z : B → B → B → Phase, j.gammaL = rephase phase z Γ ∧
      ∀ g h k, LocalEven (a.cut.endRegion D r F.cell I.start) (Γ g h k) := by
  let Γ := redefine a.disk (i.interval a D r I) i.gammaL P
  let Λ := redefine a.disk (i.interval a D r I) i.gammaR Q
  have data (g h k : B) : ∃ z : Phase, j.gammaL g h k = phase z * Γ g h k ∧
      j.gammaR g h k = phase z⁻¹ * Λ g h k := by
    obtain ⟨l,u,w⟩ := gauge_pair hd hI ha hf hg p q g h k
    have m := hg'.pair hd g h k
    rw [eq,ec,ed] at m
    exact (separated_factor_phase (a.cut.separate_endpoints F.cell hI) l u m.1 m.2.1
      (w.symm.trans m.2.2)).exists
  choose z hz _ using data
  refine ⟨z,funext fun g ↦ funext fun h ↦ funext fun k ↦ hz g h k,fun g h k ↦ ?_⟩
  have t := (hg' g h k).2.1
  rw [ec,hz] at t
  have w := (phase_local _ (z g h k)).inv.mul t
  rw [inv_mul_cancel_left] at w
  exact w

end IntervalChoice
end Onsiteability
