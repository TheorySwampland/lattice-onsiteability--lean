import Onsiteability.InverseInterval

/-! # Operator support of the complete associator, before any endpoint choice -/

noncomputable section
namespace Onsiteability

variable {D : Disk} {I : Arc} {r : ℕ} {d : Cut} {c : Cell}

theorem Cut.trim_difference {u v : U}
    (p : LocalEven ((d.arcPatch D r I).sup (d.net D r c)) (u*v⁻¹))
    (h : ∀ X ∈ localAlg ((d.away D r I).sup (d.net D r c)),
      conjugate u⁻¹ X = conjugate v⁻¹ X) :
    LocalEven ((d.ends D (bufferNat r) I).sup (d.net D r c)) (u*v⁻¹) := by
  apply p.trim (S := (d.away D r I).sup (d.net D r c))
  · rw [← Finset.sup_union]
    refine Finset.sup_mono (fun i hi ↦ ?_)
    by_cases k : i ∈ d.ends D (bufferNat r) I
    · exact Finset.mem_union_left _ k
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,k⟩)
  · intro X hx
    rw [conjugate_mul,← h X hx,← conjugate_mul,mul_inv_cancel,conjugate_one]

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {i : IntervalChoice B} {a : Restriction B}

omit [Group B] in
theorem Factors.on_arc (hf : i.Factors a D r I c) (hd : D.Large r) (g h : B) :
    LocalEven ((a.cut.expanded D r I.start I.length).sup (a.cut.net D r c))
      (i.interval a D r I g h) := by
  rw [(hf.2.2 g h).2.2.2,leftPart,← value_append]
  exact (hf.concat hd g h).local_value

omit [Group B] in
theorem Factors.on_patch (hf : i.Factors a D r I c) (hd : D.Large r) (g h : B) :
    LocalEven ((a.cut.arcPatch D r I).sup (a.cut.net D r c))
      (i.interval a D r I g h) :=
  (hf.on_arc hd g h).mono (Finset.sup_mono (patch_base Finset.inter_subset_left _))

theorem gamma_range (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell) (g h k : B) :
    Bidirectional (a.cut.net D r F.cell) a.cut.inside (10*(r*r))
      (gamma a.disk (i.interval a D r I) g h k) := by
  have geo := a.cut.geometric F.cell D r
  have p := (hf.interval_range g h).mul (hf.interval_range (g*h) k) geo
  exact (p.mul (triple_range ha hf g h k).inv geo).widen (by omega)

theorem gamma_support (he : Central e) (hd : D.Large r) (ha : a.Agrees D r F s)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell) (g h k : B) :
    LocalEven ((a.cut.ends D (bufferNat r) I).sup (a.cut.net D r F.cell))
      (gamma a.disk (i.interval a D r I) g h k) := by
  let O := a.omegaBoundary D r F s
  have geo := a.cut.geometric F.cell D r
  have d := (ha.2 g).1.both
  have p := hf.on_patch hd
  apply Cut.trim_difference
  · exact ((p g h).mul (p (g*h) k)).mul (((d.transport geo Finset.inter_subset_left
      (hf.on_arc hd h k)).mul (p g (h*k))).inv)
  intro X hx
  have m := localAlg_mono (Finset.sup_mono (f := a.cut.net D r F.cell)
    (patch_base (a.cut.away_inside D r I) 0)) hx
  obtain ⟨a₁,m₁⟩ := inverse_step hd hb hf g h (by omega) m
  have a₂ := inverse_away hd hb hf (g*h) k (by omega) m₁
  have m₂ := d.inv.then_patch geo m
  obtain ⟨a₃,m₃⟩ := inverse_step hd hb hf h k (by omega) m₂
  have a₄ := inverse_away hd hb hf g (h*k) (by omega) (d.then_patch geo m₃)
  have law : O g h * O (g*h) k = act (a.disk g) (O h k) * O g (h*k) :=
    mul_inv_eq_one.mp (Restriction.Agrees.full_associator he ha g h k)
  have step := congrArg (fun u ↦ conjugate u⁻¹ X) law
  simp only [O,act,mul_inv_rev,inv_inv,conjugate_mul] at step ⊢
  rw [a₁,a₂,a₃,a₄]
  exact step

theorem gamma_factors (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h k : B) :
    ∃ x y : U, EndpointPair (a.cut.capRegion D r F.cell I.start)
      (a.cut.capRegion D r F.cell (I.start+I.length)) x y ∧
      gamma a.disk (i.interval a D r I) g h k = x*y :=
  Cut.factor_ends hd hI (gamma_range ha hf g h k) (by omega) (gamma_support he hd ha hb hf g h k)

end IntervalChoice
end Onsiteability
