import Onsiteability.PassageInput

/-! # Exact agreement on the deep part of the interval, including odd inputs -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {p : Passage} {j k : ℕ} {X : Op} {u : U}

theorem Motion.deep (h : p.Motion k u) (hk : k ≤ 12) (hj : j ≤ 10)
    (hx : X ∈ localAlg (p.inside j)) : conjugate u X ∈ localAlg (p.inside (j+1)) := by
  unfold inside Passage.deep
  rw [← Nat.add_assoc]
  exact h.map hk (by omega) hx

theorem inverse_truncated {C : Circuit} (vc : ValidCircuit p.n (p.d.belt p.D p.r) 0 p.r C)
    (hj : j+1 ≤ 10) (hx : X ∈ localAlg (p.inside j)) :
    conjugate (p.truncated C)⁻¹ X = conjugate (value C)⁻¹ X := by
  have h := localAlg_mono (Finset.sup_mono (f := p.n) (patch_base (p.deep_sub j) 0)) hx
  have sub : ∀ x ∈ patch p.d.inside (p.deep j) (0+p.r*p.r), x ∈ p.d.belt p.D p.r →
      x ∈ p.original.slice (p.a-10*p.w) (p.b+10*p.w) := by
    rw [zero_add]
    intro x u hb
    have z := p.deep_belt hj (p.deep_patch (by omega) u) hb
    exact p.original.slice_mono (by linarith [p.pos]) (by linarith [p.pos]) z
  have t := (vc.adj.patch p.geo.separated Finset.inter_subset_left sub h).2
  rw [cutoff_adj,adjCircuit_value,adjCircuit_value] at t
  exact t.symm

theorem circuit_motion {C : Circuit} (vc : ValidCircuit p.n (p.d.belt p.D p.r) 0 p.r C) :
    p.Motion 1 (value C) := by
  rw [Motion,one_mul]
  exact (diskQCA_of_circuit p.geo (vc.enlarge (Finset.coe_subset.mpr Finset.inter_subset_left))).both

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {a : Restriction B} {i : IntervalChoice B}

theorem Input.inverse_op (y : p.Input s f a i) (g h : B) (hj : j+1 ≤ 10)
    (hx : X ∈ localAlg (p.inside j)) :
    conjugate (p.op a i g h)⁻¹ X =
      conjugate (a.omegaBoundary p.D p.r f s g h)⁻¹ X := by
  obtain ⟨_,vc,eq⟩ := y.boundary g h
  rw [y.cell,y.cut] at vc
  have ep : LocalEven ((p.d.ends p.D p.r p.I).sup p.n) (i.adjustL g h * i.adjustR g h) := by
    have t := (y.factors.2.2 g h).1.product
    rw [y.cell,y.cut] at t
    rw [Cut.ends,Finset.sup_union]
    exact t
  have fix := ep.inv.fixes (p.geo.separated.on_sets (p.deep_disjoint (by omega : j ≤ 10))) hx
  have q := localAlg_mono (Finset.sup_mono (f := p.n) (patch_base (p.deep_sub j) 0)) hx
  have sub : ∀ x ∈ patch p.d.inside (p.deep j) (0+p.r*p.r), x ∈ p.d.belt p.D p.r →
      x ∈ p.d.strip p.D p.r p.I.start p.I.length := by
    rw [zero_add]
    exact fun _ h ↦ p.deep_strip hj (p.deep_patch (by omega) h)
  have z := (vc.adj.patch p.geo.separated Finset.inter_subset_left sub q).2
  rw [cutoff_adj,adjCircuit_value,adjCircuit_value,eq] at z
  rw [op,IntervalChoice.interval,y.cut,mul_inv_rev,conjugate_mul,fix,z]

theorem Reading.inverse_op (y : p.Reading s f a i) (g h : B) (hj : j+1 ≤ 10)
    (hx : X ∈ localAlg (p.inside j)) :
    conjugate (p.op a i g h)⁻¹ X =
      conjugate (a.omegaBoundary p.D p.r f s g h)⁻¹ X :=
  y.input.inverse_op g h hj hx

end Onsiteability.Passage
