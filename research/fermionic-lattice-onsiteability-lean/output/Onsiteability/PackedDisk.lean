import Onsiteability.RecodeFormula
import Onsiteability.BeltIndex

/-! # The same physical core and the conjugated defect table on the canonical cut -/

noncomputable section
namespace Onsiteability.CommonDevice.Packing

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {d : Cut} {D : Disk} {r R : ℕ} {c : Cell}

def pack (p : Packing e d D r R c) (s : Section e) (a : Restriction B) : Restriction B :=
  ⟨outerCut D r (Nat.card B),fun g ↦ act p.w (padLift s a.disk p.total g),
    fun g h ↦ recodeCircuit p.w (a.boundary g h)⟩

variable {s : Section e} {f : Family G} (p : Packing e d D r R f.cell)
  {a : Restriction B} (ec : a.cut = d.retain D r)
  (ha : a.Agrees D R f s) (hb : a.BoundaryValid D R f s)

include p ec

theorem old_disjoint :
    Disjoint (a.cut.inside.sup (a.cut.net D R f.cell))
      ((D.outer r).sup (missing d D r (Nat.card B) f.cell)) := by
  rw [ec]
  exact p.separate

include ha in
theorem agrees (hf : Admissible e f) : (p.pack s a).Agrees D R f s := by
  refine ⟨CommonDevice.valid p.bound,fun g ↦ ⟨?_,fun X hx ↦ ?_⟩⟩
  · have h := (ha.2 g).1
    rw [ec] at h
    exact p.qca h _
  · have le : (D.core R).sup f.cell.net ≤ a.cut.inside.sup (a.cut.net D R f.cell) :=
      Finset.sup_le fun i hi ↦ Finset.le_sup_of_le (ha.1.1 hi) le_sup_left
    have fixed := p.physical _ _ hx
    have v := (ha.2 g).2 X hx
    change PlaneValue f _ X (conjugate (act p.w (a.disk g * p.total (lift s g))) X)
    rw [p.change.move,fixed,conjugate_mul,(p.onsite.1 _).fixes
      (Prod.disjoint_iff.mp (p.old_disjoint ec).symm) (localAlg_mono le hx),
      v.fixed hf p.physical fixed]
    exact v

include ha in
theorem omega (g k : B) : (p.pack s a).omegaBoundary D R f s g k =
    act p.w (a.omegaBoundary D R f s g k) := by
  let P := (outerCut D r (Nat.card B)).P D R f.cell
  have zp : act p.w P = P := Subtype.ext (p.change.fixes_parity _)
  change defect s P (fun g ↦ act p.w (padLift s a.disk p.total g)) g k = _
  rw [recode_defect _ _ _ zp]
  apply congrArg (act p.w)
  have eq : P = regionParity (a.cut.inside.sup (a.cut.net D R f.cell) ⊔
      (D.outer r).sup (missing d D r (Nat.card B) f.cell)) := by
    unfold P
    rw [ec,parity p.valid p.le,raw,Finset.sup_sup,keep_total p.valid,d.retain_net D f.cell p.le]
    rfl
  rw [eq]
  exact defect_pad_disjoint s (p.old_disjoint ec) (fun i ↦ (ha.2 i).1.1.localEven) p.onsite g k

theorem circuit {A : Finset Site} {C : Circuit}
    (h : ValidCircuit (a.cut.net D R f.cell) (a.cut.inside ∩ A : Finset Site) 0 R C) :
    ValidCircuit ((outerCut D r (Nat.card B)).net D R f.cell) (D.outer r ∩ A : Finset Site)
      0 R (recodeCircuit p.w C) := by
  rw [ec] at h
  exact h.recode p.change (Finset.inter_subset_inter p.valid.2.1 (Finset.Subset.refl A))
    (fun _ hi ↦ p.forward (Finset.mem_inter.mp hi).1)

include ha hb in
theorem boundary (hd : D.Large R) : (p.pack s a).BoundaryValid D R f s := by
  apply (Restriction.boundary_iff hd).mpr
  intro g k
  obtain ⟨_,v,u⟩ := hb g k
  refine ⟨p.circuit ec (A := D.collar R) v,?_⟩
  change value (recodeCircuit p.w (a.boundary g k)) = _
  rw [recode_value,u,p.omega ec ha]

end Onsiteability.CommonDevice.Packing
