import Onsiteability.EndpointSeparation

/-!
# Scalarity of the actual four-operator

The two endpoint factors of the total pentagon are formed in the
same order as its unitary equality. The right discrepancy is determined
by the left one. Scalarity requires no phase test.
-/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r j : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {c : Cell} {u : U}

theorem EvenAssociators.transported (hg : i.EvenAssociators a D r I c) (hd : D.Large r)
    (p : Bidirectional (a.cut.net D r c) a.cut.inside j u) (b : j ≤ 11*(r*r)) (g h k : B) :
    SeparatedProduct (a.cut.endpoint D r c I.start) (a.cut.endpoint D r c (I.start+I.length))
      (act u (gamma a.disk (i.interval a D r I) g h k)) (act u (i.gammaL g h k))
      (act u (i.gammaR g h k)) := by
  obtain ⟨eq,l,q⟩ := hg g h k
  have v : r + 8*j ≤ 2*bufferNat r := by
    have := bufferNat_step r
    have := bufferNat_le r
    omega
  have geo := a.cut.geometric c D r
  exact ⟨p.at_cap geo l v hd.cap_room,p.at_cap geo q v hd.cap_room,by rw [eq,act_mul]⟩

theorem EvenAssociators.pair (hg : i.EvenAssociators a D r I c) (hd : D.Large r) (g h k : B) :
    SeparatedProduct (a.cut.endpoint D r c I.start) (a.cut.endpoint D r c (I.start+I.length))
      (gamma a.disk (i.interval a D r I) g h k) (i.gammaL g h k) (i.gammaR g h k) := by
  simpa only [one_act] using hg.transported hd
    (Bidirectional.identity (a.cut.geometric c D r)) (Nat.zero_le _) g h k

/-- No hypothesis of endpoint support, scalarity, closedness or exactness. -/
theorem four_scalar (hd : D.Large r) (hI : D.Long r I) (ha : a.Agrees D r F s)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) (g h k l : B) :
    ∃ z : Phase, i.four a D r I g h k l = phase z := by
  let L := a.cut.endpoint D r F.cell I.start
  let R := a.cut.endpoint D r F.cell (I.start+I.length)
  let O := i.interval a D r I
  let Γ := gamma a.disk O
  have sep : Disjoint L R := a.cut.separate_endpoints F.cell hI
  have geo := a.cut.geometric F.cell D r
  have d := (ha.2 g).1.both
  have u := hg.pair hd g h k
  have v := hg.transported hd (d.act (hf.interval_range h k) geo) (by omega) g (h*k) l
  have w := hg.transported hd d (by omega) h k l
  have top := (u.mul sep v).mul sep w
  have x := hg.transported hd (hf.interval_range g h) (by omega) (g*h) k l
  let z := (i.deltaL a D r I g h k l)⁻¹ * delta a.disk O O g h k l
  have y : SeparatedProduct L R (delta a.disk O O g h k l) (i.deltaL a D r I g h k l) z :=
    ⟨delta_left hd hI ha hb hf g h k l,delta_right hd hI ha hb hf g h k l,
      (mul_inv_cancel_left _ _).symm⟩
  have t := hg.transported hd ((pair_range ha g h).act (hf.interval_range k l) geo)
    (by omega) g h (k*l)
  have bot := (x.mul sep y).mul sep t
  have both := top.mul sep (bot.inv sep)
  have whole : nu a.disk O O Γ g h k l = 1 := nu_total _ _ _ _ _ _
  exact both.scalar_of_identity whole sep

theorem four_unique (hd : D.Large r) (hI : D.Long r I) (ha : a.Agrees D r F s)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) :
    ∃! z : B → B → B → B → Phase, ∀ g h k l, i.four a D r I g h k l = phase (z g h k l) := by
  choose z hz using four_scalar hd hI ha hb hf hg
  refine ⟨z,hz,fun y hy ↦ ?_⟩
  funext g h k l
  exact phase_injective ((hy g h k l).symm.trans (hz g h k l))

end Onsiteability.IntervalChoice
