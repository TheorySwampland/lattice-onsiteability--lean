import Onsiteability.AttachedFactors

/-!
# Product law on the chosen interval, including the two endpoint supports

Apply the rotation signs to a specified disk and a specified pair of
interval schedules. The right discrepancy uses the *total* discrepancy
after enlargement. The old four-operator need not be a coboundary.
-/

noncomputable section
namespace Onsiteability.OddEndpoint

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s : Section e) {V : G →* U} {χ : B → B → Bit}
  {F : Family G} {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B}
  {i : IntervalChoice B} (p : Collar a.cut D r F.cell)
  {x m y z t w : Address} {l : B → B → Circuit} (q : B → B → Circuit)
  (b : B → B → B → Phase)

/-- Multiplying the left discrepancy by a scalar multiplies the right
quotient by the inverse scalar, with no need to refactor the total. -/
theorem support_step {L R L' R' : Region} (hL : L ≤ L') (hR : R ≤ R')
    {u u' v v' : U} {c : Phase} (hu : LocalEven L u) (hv : LocalEven R (u⁻¹*v))
    (hu' : u' = u * phase c) (hv' : v' = v) :
    LocalEven L' u' ∧ LocalEven R' (u'⁻¹*v') := by
  rw [hu',hv',mul_inv_rev,mul_assoc]
  exact ⟨(hu.mono hL).mul (phase_local _ _),(phase_local _ _).inv.mul (hv.mono hR)⟩

theorem attached_law (he : Central e) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hg : i.EvenAssociators a D r I F.cell)
    (hd : i.EndpointSupport a D r I F.cell) (hχ : Closed χ)
    (hv : Onsite e (a.cut.inside.sup p.add) V)
    (hx : SpinTwist V x z) (hm : SpinTwist V m t) (hy : SpinTwist V y w)
    (hz : z ≠ w) (hxy : x ≠ y) (hxm : x ≠ m) (hym : y ≠ m)
    (ix : x ∈ (a.cut.inside.sup p.add).1) (im : m ∈ (a.cut.inside.sup p.add).1)
    (iy : y ∈ (a.cut.inside.sup p.add).1) (iz : z ∈ (a.cut.inside.sup p.add).2)
    (ez : z ∈ (p.result.endRegion D r F.cell I.start).2)
    (ew : w ∈ (p.result.endRegion D r F.cell (I.start + I.length)).2)
    (hl : ∀ g h, value (l g h) = cord χ x m g h) :
    let j := attach s V χ i x y l q b
    let a' := a.enlarged s p V
    j.EvenAssociators a' D r I F.cell ∧ j.EndpointSupport a' D r I F.cell ∧
      ∀ g h k u, j.four a' D r I g h k u =
        i.four a D r I g h k u * phase (correction s χ g h k u) := by
  intro j a'
  let R := a.cut.inside.sup (a.cut.net D r F.cell)
  let S := a.cut.inside.sup p.add
  have d (g) : SeparatedProduct R S (a'.disk g) (a.disk g) ((V ∘ lift s) g) :=
    .pair (ha.2 g).1.1.localEven (hv.1 _)
  have f (g h) : SeparatedProduct R S (j.leftPart g h) (i.leftPart g h) (cord χ x m g h) :=
    ⟨(hf.2.2 g h).2.1.local_value.mono (Finset.sup_mono Finset.inter_subset_left),
      power_local (pair_local ix im) _,attached_left s V χ l q b hl g h⟩
  have o (g h) : SeparatedProduct R S (j.interval a' D r I g h) (i.interval a D r I g h)
      (cord χ x y g h) := by
    obtain ⟨_,_,ht,hc⟩ := hf.2.2 g h
    refine ⟨?_,power_local (pair_local ix iy) _,attached_interval s V χ l q b p hb hf ix iy g h⟩
    rw [hc]
    exact (f g h).1.mul (ht.local_value.mono (Finset.sup_mono Finset.inter_subset_left))
  have g₁ (g h k) : SeparatedProduct R S (j.gammaL g h k) (i.gammaL g h k)
      (left s V χ x g h k) :=
    .pair ((hg g h k).2.1.mono (Finset.sup_mono Finset.inter_subset_left))
      ((even_left s hx _ _ _).mono ⟨Finset.empty_subset _,Finset.singleton_subset_iff.mpr iz⟩)
  refine ⟨fun g h k ↦ ?_,fun g h k u ↦ ?_,fun g h k u ↦ ?_⟩
  · obtain ⟨hγ,h₁,h₂⟩ := hg g h k
    have hR : LocalEven R (i.gammaR g h k) :=
      h₂.mono (Finset.sup_mono Finset.inter_subset_left)
    have hc := hR.commute (g₁ g h k).2.1 (Prod.disjoint_iff.mp p.disjoint)
    refine ⟨?_,(h₁.mono (p.grow_end _)).mul ((even_left s hx _ _ _).mono ⟨Finset.empty_subset _,Finset.singleton_subset_iff.mpr ez⟩),
      (h₂.mono (p.grow_end _)).mul ((even_right s hy _ _ _).mono ⟨Finset.empty_subset _,Finset.singleton_subset_iff.mpr ew⟩)⟩
    rw [(SeparatedProduct.associator p.disjoint d o g h k).2.2,hγ,
      associator s hx hy hz hxy hχ,interchange hc]
    rfl
  · obtain ⟨h₁,h₂⟩ := hd g h k u
    refine support_step (p.grow_end _) (p.grow_end _) (c := crossingSign (χ g h) (χ k u))
      h₁ h₂ ?_ ?_
    · rw [IntervalChoice.deltaL,(SeparatedProduct.discrepancy p.disjoint d o f g h k u).2.2,
        discrepancy s χ he hv hx hm ix im hxy hxm hym]
      rfl
    · rw [(SeparatedProduct.discrepancy p.disjoint d o o g h k u).2.2,
        total s χ he hv hx hy ix iy,mul_one]
  · rw [IntervalChoice.four,SeparatedProduct.four p.disjoint d o f g₁,
      four s he hv hx hy hm hz ix im hxy hxm hym hχ]
    rfl

end Onsiteability.OddEndpoint
