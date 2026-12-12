import Onsiteability.Relift

/-!
# Section independence of the full compatible test

One cutoff and one boundary family work for the new section. The same
interval choices then pass, with their original three-cochains.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} (t : Section e)
  {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B} {F : Family G}

/-- This transport only needs evenness of the actual lifts. -/
theorem IntervalChoice.Valid.relift {i : IntervalChoice B}
    (h : i.Valid a D r I F.cell) (ha : a.Agrees D r F s) :
    i.Valid (a.relift s t D r F.cell) D r I F.cell := by
  let R := a.cut.inside.sup (a.cut.net D r F.cell)
  have hl (g k) : LocalEven R (i.leftPart g k) :=
    (h.1.2.2 g k).2.1.local_value.mono (Finset.sup_mono Finset.inter_subset_left)
  have ho (g k) : LocalEven R (i.interval a D r I g k) := by
    obtain ⟨_,_,ht,he⟩ := h.1.2.2 g k
    rw [he]
    exact (hl g k).mul (ht.local_value.mono (Finset.sup_mono Finset.inter_subset_left))
  have hΓ (g k l) : LocalEven R (i.gammaL g k l) :=
    (h.2.1 g k l).2.1.mono (Finset.sup_mono Finset.inter_subset_left)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := offset_formulas t s (fun g ↦ (ha.2 g).1.1.localEven) ho hl hΓ
  let b := a.relift s t D r F.cell
  have hg : gamma b.disk (i.interval b D r I) = gamma a.disk (i.interval a D r I) := h₁
  have hd : i.deltaL b D r I = i.deltaL a D r I := h₂
  have ht : delta b.disk (i.interval b D r I) (i.interval b D r I) =
      delta a.disk (i.interval a D r I) (i.interval a D r I) := h₃
  have hf : i.four b D r I = i.four a D r I := h₄
  change i.Valid b D r I F.cell
  refine ⟨h.1,fun g k l ↦ ?_,fun g k l m ↦ ?_,fun g k l m ↦ ?_⟩
  · rw [hg]
    exact h.2.1 g k l
  · rw [hd,ht]
    exact h.2.2.1 g k l m
  · rw [hf]
    exact h.2.2.2 g k l m

theorem Vanishing.relift (h : Vanishing s F) (he : Central e) (hF : Admissible e F) :
    Vanishing t F := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun D hD ↦ ?_⟩
  obtain ⟨a,ha,hb,hi⟩ := h D hD
  refine ⟨_,ha.relift t he hF,hb.relift t ha he,fun I hI ↦ ?_⟩
  obtain ⟨i,h⟩ := hi I hI
  exact ⟨i,h.relift t ha⟩

theorem section_independent (s : Section e) (he : Central e) (hF : Admissible e F) :
    Vanishing s F ↔ Vanishing t F :=
  ⟨fun h ↦ h.relift t he hF,fun h ↦ h.relift s he hF⟩

end Onsiteability
