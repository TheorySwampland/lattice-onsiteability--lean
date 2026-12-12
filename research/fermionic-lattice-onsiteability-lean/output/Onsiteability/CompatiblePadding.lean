import Onsiteability.Collar

/-!
# Preserving one compatible vanishing witness under collar enlargement

The same boundary circuits, endpoint choices, interval factorizations,
associators and three-cochains are reused. The formulas recompute Delta and
the four-phase from those data. The new lift includes the section of the
added representation and its grading is the full new disk grading.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} (s : Section e)
  {F : Family G} {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B}
  (p : Collar a.cut D r F.cell) (V : G →* U)

theorem IntervalChoice.enlarged_factors {i : IntervalChoice B} (h : i.Factors a D r I F.cell) :
    i.Factors (a.enlarged s p V) D r I F.cell := by
  refine ⟨h.1,h.2.1,fun g k ↦ ?_⟩
  obtain ⟨⟨hl,hr,hd⟩,h₁,h₂,he⟩ := h.2.2 g k
  exact ⟨⟨localAlg_mono (p.grow_end _) hl,localAlg_mono (p.grow_end _) hr,hd⟩,
    p.grow_circuit h₁,p.grow_circuit h₂,he⟩

theorem IntervalChoice.enlarged_valid (ha : a.Agrees D r F s)
    (hv : Onsite e (a.cut.inside.sup p.add) V) {i : IntervalChoice B}
    (h : i.Valid a D r I F.cell) : i.Valid (a.enlarged s p V) D r I F.cell := by
  let R := a.cut.inside.sup (a.cut.net D r F.cell)
  have h₁ (g k) : LocalEven R (i.leftPart g k) :=
    (h.1.2.2 g k).2.1.local_value.mono (Finset.sup_mono Finset.inter_subset_left)
  have h₂ (g k) : LocalEven R (i.interval a D r I g k) := by
    obtain ⟨_,_,ht,he⟩ := h.1.2.2 g k
    rw [he]
    exact (h₁ g k).mul (ht.local_value.mono (Finset.sup_mono Finset.inter_subset_left))
  have h₃ (g k l) : LocalEven R (i.gammaL g k l) :=
    ((h.2.1 g k l).2.1).mono (Finset.sup_mono Finset.inter_subset_left)
  obtain ⟨hγ,hδ,hδ',hν⟩ := interval_pad s p.disjoint hv
    (fun g ↦ (ha.2 g).1.1.localEven) h₂ h₁ h₃
  let a' := a.enlarged s p V
  have hg : gamma a'.disk (i.interval a' D r I) = gamma a.disk (i.interval a D r I) := hγ
  have hl : i.deltaL a' D r I = i.deltaL a D r I := hδ
  have ht : delta a'.disk (i.interval a' D r I) (i.interval a' D r I) =
      delta a.disk (i.interval a D r I) (i.interval a D r I) := hδ'
  have hf : i.four a' D r I = i.four a D r I := hν
  change i.Valid a' D r I F.cell
  refine ⟨i.enlarged_factors s p V h.1,?_,?_,?_⟩
  · intro g k l
    obtain ⟨he,hg₁,hg₂⟩ := h.2.1 g k l
    rw [hg]
    exact ⟨he,hg₁.mono (p.grow_end _),hg₂.mono (p.grow_end _)⟩
  · intro g k l m
    obtain ⟨hs,hs'⟩ := h.2.2.1 g k l m
    rw [hl,ht]
    exact ⟨hs.mono (p.grow_end _),hs'.mono (p.grow_end _)⟩
  · intro g k l m
    rw [hf]
    exact h.2.2.2 g k l m

/-- Simultaneously extend the chosen disk restriction and *all* its
compatible interval witnesses, without any new endpoint or cochain choice. -/
theorem compatible_padding
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    {v : Site → G →* U} (hv : ∀ x ∈ a.cut.inside, Onsite e (p.add x) (v x)) :
    ∃ a' : Restriction B, a'.cut = p.result ∧ a'.boundary = a.boundary ∧
      (∀ g, a'.disk g = a.disk g * onsiteProduct a.cut.inside.toList v (lift s g)) ∧
      a'.Agrees D r F s ∧ a'.BoundaryValid D r F s ∧
      (∀ g h, a'.omegaBoundary D r F s g h = a.omegaBoundary D r F s g h) ∧
      ∀ I i, IntervalChoice.Valid i a D r I F.cell → i.Valid a' D r I F.cell := by
  obtain ⟨W,hW,he,hq⟩ := onsite_product_disk p.geometric hv r
  refine ⟨a.enlarged s p W,rfl,rfl,fun g ↦ ?_,a.enlarged_agrees s p W ha hW hq,
    a.enlarged_boundary s p W ha hb hW,a.enlarged_omega s p W ha hW,
    fun _ _ hi ↦ IntervalChoice.enlarged_valid s p W ha hW hi⟩
  change a.disk g * W (lift s g) = _
  rw [he]

end Onsiteability
