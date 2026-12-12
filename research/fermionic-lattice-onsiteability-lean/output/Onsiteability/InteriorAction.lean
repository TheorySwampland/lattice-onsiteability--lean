import Onsiteability.ArcMiddle

/-!
# Interior comparison in equation (60)

The two conjugating operators can differ by regional parity on odd
inputs. Their restrictions to all even interior inputs agree exactly.
The two endpoint changes may both be odd.
-/

noncomputable section
namespace Onsiteability

theorem EndpointPair.product {R S : Region} {u v : U} (h : EndpointPair R S u v) :
    LocalEven (R ⊔ S) (u*v) := by
  refine ⟨mul_mem (localAlg_mono le_sup_left h.1) (localAlg_mono le_sup_right h.2.1),?_⟩
  change grade (u.val * v.val) = u.val * v.val
  rcases h.2.2 with ⟨a,b⟩ | ⟨a,b⟩
  · rw [map_mul,show grade u.val = _ from a,show grade v.val = _ from b]
  · unfold IsOdd at a b
    rw [map_mul,a,b,neg_mul_neg]

theorem even_parity_power {R : Region} {X : Op} (m : X ∈ localAlg R) (hx : IsEven X)
    (b : Bit) : conjugate (parityPower (regionParity R) b) X = X := by
  rcases bit_cases b with rfl|rfl
  · rw [parityPower_one,conjugate_one]
  · rw [parityPower_odd,regionParity_conjugate m]
    exact hx

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B}

theorem interior_conjugation (hd : D.Large r) (ht : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h : B)
    {X : Op} (hx : X ∈ localAlg ((a.cut.middle D r I).sup (a.cut.net D r F.cell)))
    (even : IsEven X) :
    conjugate (i.interval a D r I g h * a.disk (g*h)) X =
      conjugate (a.disk g * a.disk h) X := by
  let n := a.cut.net D r F.cell
  let A := a.cut.inside
  let S := a.cut.middle D r I
  let Y := conjugate (a.disk (g*h)) X
  have q := (ha.2 (g*h)).1
  have u := q.1.localEven
  have geo := a.cut.geometric F.cell D r
  have mem : Y ∈ localAlg ((patch A S (r*r)).sup n) :=
    q.2.1.patch geo u Cut.middle_inside _ hx
  have mem' : Y ∈ localAlg (A.sup n) :=
    u.ad_mem (localAlg_mono (Finset.sup_mono Cut.middle_inside) hx)
  have even' : IsEven Y :=
    (Cut.preserves_even u.2 X).trans (congrArg (conjugate (a.disk (g*h))) even)
  obtain ⟨inside,dis⟩ := a.cut.middle_patch F.cell hd ht
  obtain ⟨_,hc,eq⟩ := hb g h
  obtain ⟨loc,same⟩ := hc.patch geo.separated Finset.inter_subset_left inside mem
  have ep : LocalEven ((a.cut.ends D r I).sup n) (i.adjustL g h * i.adjustR g h) := by
    rw [Cut.ends,Finset.sup_union]
    exact (hf.2.2 g h).1.product
  have fix := ep.fixes (geo.separated.on_sets dis) loc
  rw [defect_spec s (a.cut.P D r F.cell) a.disk g h,conjugate_mul,conjugate_mul,
    conjugate_mul]
  have e' : conjugate (parityPower (a.cut.P D r F.cell) (omega s g h)) Y = Y :=
    even_parity_power mem' even' _
  change conjugate (i.interval a D r I g h) Y = conjugate (a.omegaBoundary D r F s g h)
    (conjugate (parityPower (a.cut.P D r F.cell) (omega s g h)) Y)
  rw [e',← eq,interval,conjugate_mul,← same,fix]

theorem interior_action (hd : D.Large r) (ht : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h : B)
    {x : U} (hx : LocalEven ((a.cut.middle D r I).sup (a.cut.net D r F.cell)) x) :
    act (i.interval a D r I g h * a.disk (g*h)) x = act (a.disk g * a.disk h) x :=
  Subtype.ext (interior_conjugation hd ht ha hb hf g h hx.1 hx.2)

end IntervalChoice
end Onsiteability
