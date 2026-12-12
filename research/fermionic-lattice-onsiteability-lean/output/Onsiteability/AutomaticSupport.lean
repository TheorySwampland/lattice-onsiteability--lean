import Onsiteability.EndpointScalar

/-!
# The stated endpoint support test after one uniform enlargement

The physical bound on the old discrepancy now gives exactly the two
support clauses of the original predicate on the retained disk.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r R : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {t : ℝ}

theorem Cut.endpoint_retain (d : Cut) (c : Cell) (D : Disk)
    (h : beltBound r ≤ R) (x : ℝ) :
    d.endpoint D r c x ≤ (d.retain D r).endRegion D R c x := by
  have le : 2*bufferNat r ≤ R := by
    unfold bufferNat
    unfold beltBound at h
    omega
  have hr : r ≤ R := by have := bufferNat_le r; omega
  rw [Cut.endRegion,d.retain_net D c hr]
  apply Finset.sup_mono
  intro i hi
  obtain ⟨b,k⟩ := Finset.mem_inter.mp hi
  rw [Disk.cap,Disk.band,Finset.mem_filter] at k
  refine Finset.mem_inter.mpr ⟨b,?_⟩
  rw [Disk.cap,Disk.band,Finset.mem_filter]
  obtain ⟨v,j,g,f⟩ := k
  have u : (↑(2*bufferNat r:ℕ):ℝ) ≤ R := by exact_mod_cast le
  refine ⟨Disk.collar_mono le v,j,?_⟩
  dsimp at g f ⊢
  constructor <;> linarith

theorem IntervalChoice.automatic_support (hd : D.Large R) (hR : beltBound r ≤ R)
    (hI : D.Long R I) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (ht : buffer R ≤ t) (te : t + buffer R ≤ I.length) :
    let a' := a.retained D r a.boundary
    ∃ j : IntervalChoice B, j.split = t ∧ j.Factors a' D R I F.cell ∧ OddEndpoint.Room j R ∧
      j.EndpointSupport a' D R I F.cell ∧
      (i.EvenAssociators a D r I F.cell → j.EvenAssociators a' D R I F.cell) ∧
      j.cochain = i.cochain ∧ j.interval a' D R I = i.interval a D r I ∧
      j.deltaL a' D R I = i.deltaL a D r I ∧ j.four a' D R I = i.four a D r I := by
  have hr : r ≤ R := by have := (beltBound_clearance hR).2; omega
  obtain ⟨j,ct,hj,room,_,_,l,q,v,eq,z,f⟩ := repartition hd hR hI ha hb hf ht te
  refine ⟨j,ct,hj,room,?_,?_,v,eq,z,f⟩
  · intro g k m n
    rw [z,eq]
    have ml := a.cut.endpoint_retain F.cell D hR I.start
    have mr := a.cut.endpoint_retain F.cell D hR (I.start+I.length)
    exact ⟨(delta_left (hd.lower hr) (hI.lower hr) ha hb hf g k m n).mono ml,
      (delta_right (hd.lower hr) (hI.lower hr) ha hb hf g k m n).mono mr⟩
  · intro hg g k m
    rw [eq,l,q]
    obtain ⟨e',x,y⟩ := hg g k m
    exact ⟨e',x.mono (a.cut.end_widen _ hd hr _),y.mono (a.cut.end_widen _ hd hr _)⟩

end Onsiteability
