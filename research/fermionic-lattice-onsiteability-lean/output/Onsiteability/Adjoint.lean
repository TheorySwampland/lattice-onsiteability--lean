import Onsiteability.Cone

/-!
# Exact circuit adjoints and concatenation

These identities are used in the disk restriction of a conjugating circuit.
The operations preserve the same spatial support and use the stated depth.
-/

noncomputable section
namespace Onsiteability

/-- Adjoint gate, keeping its geometric support. -/
def adjGate (g : Gate) : Gate := ⟨g.support, g.op⁻¹⟩

/-- Reverse the order, even within a layer, so evaluation is definably ordered. -/
def adjLayer (l : Layer) : Layer := (l.map adjGate).reverse

/-- Exact inverse circuit. -/
def adjCircuit (C : Circuit) : Circuit := (C.map adjLayer).reverse

theorem adjLayer_value (l : Layer) : layerValue (adjLayer l) = (layerValue l)⁻¹ := by
  simp only [adjLayer, layerValue, List.prod_inv_reverse, List.map_reverse, List.map_map]
  rfl

theorem adjCircuit_value (C : Circuit) : value (adjCircuit C) = (value C)⁻¹ := by
  simp only [adjCircuit, value, List.prod_inv_reverse, List.map_reverse, List.map_map]
  simp only [Function.comp_def, adjLayer_value]

theorem cutoff_adj (D : Finset Site) (C : Circuit) :
    cutoff D (adjCircuit C) = adjCircuit (cutoff D C) := by
  simp only [cutoff, adjCircuit, List.map_reverse, List.map_map, Function.comp_def,
    adjLayer, List.filter_reverse, List.filter_map, adjGate]
  rfl

theorem cutoff_append (D : Finset Site) (C C' : Circuit) :
    cutoff D (C ++ C') = cutoff D C ++ cutoff D C' := List.map_append

theorem value_append (C C' : Circuit) : value (C ++ C') = value C * value C' := by
  simp [value]

variable {L r : ℕ} {net : Site → Region} {S : Set Site}

theorem ValidLayer.adj {l : Layer} (h : ValidLayer net S L r l) :
    ValidLayer net S L r (adjLayer l) := by
  constructor
  · rw [adjLayer, List.pairwise_reverse, List.pairwise_map]
    exact h.1.imp fun {_ _} hd ↦ hd.symm
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    have hv := h.2 a ha
    exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.inv⟩

theorem ValidCircuit.adj {C : Circuit} (h : ValidCircuit net S L r C) :
    ValidCircuit net S L r (adjCircuit C) := by
  refine ⟨by simpa [adjCircuit] using h.1, ?_⟩
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  exact (h.2 _ hk).adj

theorem ValidLayer.mono {l : Layer} {s : ℕ} (h : ValidLayer net S L r l) (hrs : r ≤ s) :
    ValidLayer net S L s l := by
  refine ⟨h.1, fun g hg ↦ ?_⟩
  obtain ⟨hne, hsub, hsmall, he⟩ := h.2 g hg
  refine ⟨hne, hsub, ?_, he⟩
  intro x hx y hy
  obtain ⟨z, h₁, h₂⟩ := hsmall x hx y hy
  exact ⟨z, h₁.trans hrs, h₂.trans hrs⟩

/-- Circuit for conjugation by the inverse of `W` of one layer. -/
def dressed (W : Circuit) (l : Layer) : Circuit := adjCircuit W ++ [l] ++ W

theorem dressed_value (W : Circuit) (l : Layer) :
    value (dressed W l) = (value W)⁻¹ * layerValue l * value W := by
  rw [dressed, value_append, value_append, adjCircuit_value]
  simp [value]

theorem dressed_valid {W : Circuit} {l : Layer} (hw : ValidCircuit net S L r W)
    (hl : ValidLayer net S L r l) : ValidCircuit net S L (2*r+1) (dressed W l) := by
  constructor
  · simp only [dressed, List.length_append, adjCircuit, List.length_reverse, List.length_map,
      List.length_cons, List.length_nil]
    have h := hw.1
    omega
  · intro k hk
    simp only [dressed, List.mem_append, List.mem_singleton] at hk
    rcases hk with (hk | rfl) | hk
    · exact (hw.adj.2 _ hk).mono (by omega)
    · exact hl.mono (by omega)
    · exact (hw.2 _ hk).mono (by omega)

theorem cutoff_dressed (D : Finset Site) (W : Circuit) (l : Layer) :
    cutoff D (dressed W l) =
      dressed (cutoff D W) (l.filter fun g ↦ decide (g.support ⊆ D)) := by
  rw [dressed, cutoff_append, cutoff_append, cutoff_adj]
  rfl

end Onsiteability
