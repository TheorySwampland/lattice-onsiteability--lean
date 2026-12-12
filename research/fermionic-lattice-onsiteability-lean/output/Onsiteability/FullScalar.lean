import Onsiteability.PhaseLaw

/-!
# Canonical scalar obstruction for full product labels

In the full alphabet version of the fixed scalar model, the phase laws
and both spatial lifts are consequences of the physical hypotheses.
Only the vanishing of the extracted scalar strong class remains as a test.
-/

noncomputable section
namespace Onsiteability

variable {G B X : Type} [Group G] [Group B] [MulAction B X]
  {e : Extension G B} {F : Family G} {d : B → Density.Rule X Angle}

/-- Same scalar model as ScalarAt, with every periodic label configuration
represented in at least one nonzero sector, as for independent product labels. -/
def FullScalarAt (e : Extension G B) (F : Family G) (d : B → Density.Rule X Angle)
    (L q m r : ℕ) : Prop :=
  ∃ (b : Blocking L) (v u : Site → G →* U),
    b.Bounded r ∧
    (∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) ∧
      Reference e (b.auxiliary x) (v x) ∧ Onsite e (b.enlarged F.cell x) (u x)) ∧
    ∃ (n : ℕ) (p : Readout X (Fin n) (b.net F.cell) L q m r), p.Full ∧
      ∀ g, ∃ z : Angle, ∀ i, ∃ j,
        p.label j = e.rightHom g • p.label i ∧
        p.P j * ((b.product u g).val * p.P i) = (b.product u g).val * p.P i ∧
        (F.op L g * b.product v g).val * p.P i =
          scalar (z + Density.total m (p.label i) (d (e.rightHom g))) *
            ((b.product u g).val * p.P i)

def FullScalar (e : Extension G B) (F : Family G) (d : B → Density.Rule X Angle) : Prop :=
  ∃ q M r : ℕ, 0 < q ∧ F.cell.q ∣ q ∧ ∀ m, M ≤ m → FullScalarAt e F d (q*m) q m r

theorem FullScalar.fixed (hs : FullScalar e F d) : FixedScalar e F d := by
  obtain ⟨q,M,r,hq,hqd,h⟩ := hs
  refine ⟨q,M,r,hq,hqd,fun m hm ↦ ?_⟩
  obtain ⟨b,v,u,hb,hv,n,p,_,hp⟩ := h m hm
  exact ⟨b,v,u,hb,hv,n,p,hp⟩

theorem FullScalar.laws (hs : FullScalar e F d) (ha : Admissible e F) : Density.Laws d := by
  obtain ⟨s⟩ := section_exists e
  obtain ⟨q,M,r,hq,hqd,h⟩ := hs
  obtain ⟨N,_,ha⟩ := ha
  refine ⟨M+N+1,fun m hm ↦ ?_⟩
  obtain ⟨b,v,u,hb,hv,n,p,hfull,hp⟩ := h m (by omega)
  have hl : Compatible F.cell.q N (q*m) :=
    ⟨Nat.mul_pos hq (by omega),
      (show N ≤ m by omega).trans (Nat.le_mul_of_pos_left _ hq),dvd_mul_of_dvd_left hqd _⟩
  obtain ⟨hc,hprod,hone,hpar⟩ := ha _ hl
  let U₀ : G →* U := ⟨⟨F.op (q*m),hone⟩,fun i j ↦ (hprod i j).symm⟩
  have hU : Onsite e ((torus (q*m)).sup F.cell.net) U₀ :=
    ⟨fun g ↦ (hc g).2.local_value,hpar⟩
  have hw : ValidCircuit (b.net F.cell) (torus (q*m)) (q*m) 0 [] :=
    ⟨le_rfl,fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  obtain ⟨A,hA,hA'⟩ := b.source_rep F.cell (fun x hx ↦ (hv x hx).1) hU hw
  obtain ⟨V,hV,hV'⟩ := b.target_rep F.cell (fun x hx ↦ (hv x hx).2.2)
  refine p.phaseLaw s hfull (hA.2.trans hV.2.symm) d (fun g ↦ ?_)
  rw [hA',hV']
  simpa only [show U₀ g = F.op (q*m) g from rfl, show value [] = 1 from rfl, one_mul, inv_one, mul_one] using hp g

/-- Extraction of a genuine four-cocycle on the quotient. Any two choices
of corrections and spatial lifts give the same vanishing criterion. -/
theorem FullScalar.extract (hs : FullScalar e F d) (ha : Admissible e F) (o : X) :
    ∃ (z : B → Angle) (a b : B → B → Density.Rule X Angle)
      (c : B → B → B → Density.Rule X Angle),
      Density.Lifts (Density.recenter d z) a b c ∧
      (∀ g h i j k, Density.d₄ Density.trivial (Density.strong o c) g h i j k = 0) ∧
      (Density.StrongTrivial d ↔ ∃ t, ∀ g h i j, Density.strong o c g h i j =
        Density.d₃ Density.trivial t g h i j) := by
  obtain ⟨z,a,b,c,h⟩ := (hs.laws ha).lifts o
  exact ⟨z,a,b,c,h,h.cocycle o,(h.strongTrivial_iff o).trans (h.strongZero_iff o)⟩

/-- The scalar sufficiency test with all lifts produced from the input laws.
The conclusion uses the original exact-unitary predicate. -/
theorem full_scalar_sufficient [Fintype B]
    (ha : Admissible e F) (hs : FullScalar e F d)
    (o : X) (base : X → B) (hbase : ∀ g x, base (g • x) = g * base x)
    (hz : ∀ z a b c, Density.Lifts (Density.recenter d z) a b c →
      ∃ t, ∀ g h i j, Density.strong o c g h i j = Density.d₃ Density.trivial t g h i j) :
    StablyOnsite e F := by
  obtain ⟨z,a,b,c,h,_,he⟩ := hs.extract ha o
  exact onsite_of_strong_trivial ha hs.fixed base hbase (he.mpr (hz z a b c h))

end Onsiteability
