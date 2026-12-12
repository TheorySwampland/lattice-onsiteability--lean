import Onsiteability.PreparedBoundary

/-!
# The first obstruction gives a common system of boundary circuits

No choice of interval factors is used here. The increase of the common
bound depends only on the input bound and the order of the quotient.
The old net and the enlarged net have the very same operator defects.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {D : Disk} {a : Restriction B} {F : Family G} {r R : ℕ}

theorem Restriction.assemble_boundary (he : Central e) (hd : D.Large R)
    (hr : regularBound B r ≤ R) (ha : a.Agrees D r F s) (hi : After.Initial a D r F s) :
    ∃ b : Restriction B, b.cut = a.cut.retain D r ∧ b.disk = a.disk ∧
      b.Agrees D R F s ∧ After.Initial b D R F s ∧
    ∃ (p : Collar b.cut D R F.cell) (v : Site → G →* U),
      p.add = RegularNet.partialNet B (innerBand D r) ∧
      (∀ i, Onsite e (p.add i) (v i) ∧ Reference e (p.add i) (v i)) ∧
      (After.extended s b p v).Agrees D R F s ∧
      (After.extended s b p v).BoundaryValid D R F s ∧
      ∀ g k, (b.boundary g k).length = 4 ∧
        b.omegaBoundary D R F s g k = a.omegaBoundary D r F s g k ∧
        (After.extended s b p v).omegaBoundary D R F s g k = a.omegaBoundary D r F s g k ∧
        value (b.boundary g k) = a.omegaBoundary D r F s g k := by
  obtain ⟨h₀,h₁,h₂⟩ := regularBound_spec B r
  obtain ⟨b,eb,ed,hb,eq,bi,p,hp,hc⟩ :=
    Restriction.prepared hd (h₀.trans hr) (h₁.trans hr) (h₂.trans hr) ha hi
  obtain ⟨v,hv⟩ := RegularNet.partial_reference s he (innerBand D r)
  rw [← hp] at hv
  obtain ⟨V,hV,hprod,hq⟩ := onsite_product_disk (A := b.cut.inside) p.geometric
    (fun i _ ↦ (hv i).1) R
  have same : After.extended s b p v = b.enlarged s p V := by
    unfold After.extended Restriction.enlarged padLift
    simp only [hprod]
  refine ⟨b,eb,ed,hb,bi,p,v,hp,hv,?_⟩
  rw [same]
  have stable := b.enlarged_omega s p V hb hV
  refine ⟨b.enlarged_agrees s p V hb hV hq,(Restriction.boundary_iff hd).mpr ?_,
    fun g k ↦ ⟨(hc g k).1,eq g k,(stable g k).trans (eq g k),
      (hc g k).2.2.trans (eq g k)⟩⟩
  intro g k
  rw [stable]
  exact (hc g k).2

end Onsiteability

namespace Onsiteability.After

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {F : Family G} {allow : Bool}

/-- Uniform equivalence for the first test, before making any interval choices.
On the right the initial register set still carries the original defect.
One reference system is shared by the entire table of four-layer circuits. -/
theorem initial_iff_circuits (he : Central e) :
    (∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      Available allow a.cut ∧ a.Agrees D r F s ∧ Initial a D r F s) ↔
    (∃ R : ℕ, 0 < R ∧ ∀ D : Disk, D.Large R → ∃ b : Restriction B,
      Available allow b.cut ∧ b.Agrees D R F s ∧
      ∃ (p : Collar b.cut D R F.cell) (v : Site → G →* U),
        (∀ i, Onsite e (p.add i) (v i) ∧ Reference e (p.add i) (v i)) ∧
        (extended s b p v).Agrees D R F s ∧ ∀ g k,
          LocalEven ((b.cut.belt D R).sup (b.cut.net D R F.cell))
            (b.omegaBoundary D R F s g k) ∧
          (b.boundary g k).length = 4 ∧
          ValidCircuit (p.result.net D R F.cell) (p.result.belt D R) 0 R (b.boundary g k) ∧
          value (b.boundary g k) = b.omegaBoundary D R F s g k ∧
          (extended s b p v).omegaBoundary D R F s g k = b.omegaBoundary D R F s g k) := by
  constructor
  · rintro ⟨r,hr,h⟩
    have le : r ≤ regularBound B r := (Nat.le_add_right r 6).trans (regularBound_spec B r).1
    refine ⟨_,lt_of_lt_of_le hr le,fun D hd ↦ ?_⟩
    obtain ⟨a,ua,ha,hi⟩ := h D (hd.lower le)
    obtain ⟨b,eb,_,hb,bi,p,v,_,hv,hb',bc,hc⟩ :=
      Restriction.assemble_boundary he hd le_rfl ha hi
    refine ⟨b,eb ▸ ua.retain,hb,p,v,hv,hb',fun g k ↦ ?_⟩
    obtain ⟨n,e₁,e₂,e₃⟩ := hc g k
    exact ⟨(bi g k).1,n,(bc g k).2.1,e₃.trans e₁.symm,e₂.trans e₁.symm⟩
  · rintro ⟨R,hR,h⟩
    refine ⟨R,hR,fun D hd ↦ ?_⟩
    obtain ⟨b,ub,hb,p,_,_,_,bc⟩ := h D hd
    refine ⟨b,ub,hb,fun g k ↦ ?_⟩
    obtain ⟨loc,_,hc,eq,_⟩ := bc g k
    refine ⟨loc,(p.index loc).mp ?_⟩
    rw [← eq]
    exact Cut.belt_index hd hc

end Onsiteability.After
