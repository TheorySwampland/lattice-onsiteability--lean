import Onsiteability.JointClearance
import Onsiteability.PentagonClosed

/-! # The two interior identities needed on the first square -/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B}

theorem patch_comparison (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h : B) {S : Finset Site} (hs : S ⊆ a.cut.inside)
    (inside : ∀ x ∈ patch a.cut.inside S (r*r+r*r), x ∈ a.cut.belt D r →
      x ∈ a.cut.strip D r I.start I.length)
    (dis : Disjoint (a.cut.ends D r I) (patch a.cut.inside S (r*r+r*r)))
    {x : U} (hx : LocalEven (S.sup (a.cut.net D r F.cell)) x) :
    act (Pentagon.F a.disk (i.interval a D r I) g h) x = act (Pentagon.H a.disk g h) x ∧
      ∀ y : U, LocalEven (a.cut.endRegion D r F.cell I.start) y →
        Commute (act (Pentagon.H a.disk g h) x) y := by
  let n := a.cut.net D r F.cell
  let Y := act (a.disk (g*h)) x
  have geo := a.cut.geometric F.cell D r
  have mem : LocalEven ((patch a.cut.inside S (r*r)).sup n) Y :=
    (ha.2 (g*h)).1.both.transport geo hs hx
  have mem' : LocalEven (a.cut.inside.sup n) Y := mem.mono (Finset.sup_mono patch_inside)
  obtain ⟨_,hc,eq⟩ := hb g h
  obtain ⟨loc,same⟩ := hc.patch geo.separated Finset.inter_subset_left inside mem.1
  have ep : LocalEven ((a.cut.ends D r I).sup n) (i.adjustL g h * i.adjustR g h) := by
    rw [Cut.ends,Finset.sup_union]
    exact (hf.2.2 g h).1.product
  constructor
  · have fix := ep.fixes (geo.separated.on_sets dis) loc
    have e' : conjugate (parityPower (a.cut.P D r F.cell) (omega s g h)) Y.val = Y.val :=
      even_parity_power mem'.1 mem'.2 _
    apply Subtype.ext
    change conjugate (i.interval a D r I g h * a.disk (g*h)) x.val =
      conjugate (a.disk g * a.disk h) x.val
    rw [defect_spec s (a.cut.P D r F.cell) a.disk g h,conjugate_mul,conjugate_mul,
      conjugate_mul]
    change conjugate (i.interval a D r I g h) Y.val = conjugate (a.omegaBoundary D r F s g h)
      (conjugate (parityPower (a.cut.P D r F.cell) (omega s g h)) Y.val)
    rw [e',← eq,interval,conjugate_mul,← same,fix]
  · intro y hy
    have a' := pair_range ha g h
    rw [two_mul] at a'
    exact (a'.transport geo hs hx).commute hy
      (geo.separated.on_sets (dis.symm.mono_right Finset.subset_union_left))

theorem at_joint (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h : B)
    {x : U} (hx : LocalEven ((a.cut.capSites D (jointRadius r) (I.start+i.split)).sup
      (a.cut.net D r F.cell)) x) :
    act (Pentagon.F a.disk (i.interval a D r I) g h) x = act (Pentagon.H a.disk g h) x ∧
      ∀ y : U, LocalEven (a.cut.endRegion D r F.cell I.start) y →
        Commute (act (Pentagon.H a.disk g h) x) y := by
  obtain ⟨inside,dis⟩ := a.cut.joint_clearance F.cell hd hI hf.1 hf.2.1
  exact patch_comparison ha hb hf g h Finset.inter_subset_left inside dis hx

end Onsiteability.IntervalChoice
