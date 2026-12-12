import Onsiteability.CloseParity

/-!
# Three even layers on a block-preserving strip

On an open strip the first block absorbs parity flow. On a ring the
global even unitary supplies its last parity equation. Its phase is
incorporated into a gate in the third layer with no extra depth.
-/

noncomputable section
namespace Onsiteability.Cut

variable {n : Site → Region} {L r : ℕ} {a : Block} {l : List Block} {v : U}

def Triple (n : Site → Region) (S : Block) (L r : ℕ) (s t g : Layer) : Prop :=
  ValidLayer n S L r s ∧ ValidLayer n S L r t ∧ ValidLayer n S L r g

theorem Triple.valid {S : Block} {s t g : Layer} (h : Triple n S L r s t g) (hr : 3 ≤ r) :
    ValidCircuit n S L r [s,t,g] := by
  refine ⟨hr,fun x hx ↦ ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem three_value (s t g : Layer) :
    value [s,t,g] = layerValue s * layerValue t * layerValue g := by
  simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc]

theorem tail_sites (a : Block) (l : List Block) : sites l ⊆ sites (a::l) := by
  rw [sites]
  exact Finset.subset_union_right

theorem Path.open_strip (p : Path n L r (a::l)) (hn : Separated n)
    (hv : Preserves v) (h : Blockwise n l v) :
    ∃ s t g, Triple n (sites (a::l)) L r s t g ∧
      AgreesOn (value [s,t,g]) v ((sites l).sup n) := by
  obtain ⟨s,t,hs,ht,hw,hm⟩ := p.sweep hn (h.signs hv)
  obtain ⟨g,hg,he⟩ := p.tail.finish hn
    (fun c hc ↦ hw c (List.mem_cons_of_mem a hc)) h hm
  have sub := Finset.coe_subset.mpr (tail_sites a l)
  exact ⟨s,t,g,⟨hs,ht.enlarge sub,hg.enlarge sub⟩,by rw [three_value]; exact he⟩

theorem Path.ring (p : Path n L r (a::l)) (hn : Separated n)
    (hv : LocalEven ((sites (a::l)).sup n) v) (h : Blockwise n (a::l) v) :
    ∃ s t g, Triple n (sites (a::l)) L r s t g ∧ value [s,t,g] = v := by
  have sig := h.signs (preserves_even hv.2)
  obtain ⟨s,t,hs,ht,hw,hm⟩ := p.sweep hn (fun c hc ↦ sig c (List.mem_cons_of_mem _ hc))
  have ht' := ht.enlarge (Finset.coe_subset.mpr (tail_sites a l))
  have he := hs.local_value.mul ht'.local_value
  have m := close_parity p hn he hv hm
  obtain ⟨g,hg,eq⟩ := p.finish hn hw h m
  obtain ⟨z,hz⟩ := scalar_of_equal_ad hv (he.mul hg.local_value) (fun X hx ↦ (eq X hx).symm)
  obtain ⟨g',hg',ez⟩ := p.phase hg z
  refine ⟨s,t,g',⟨hs,ht',hg'⟩,?_⟩
  rw [three_value,ez,← mul_assoc _ (Onsiteability.phase z),(phase_central z _).symm.eq,mul_assoc (Onsiteability.phase z)]
  exact hz.symm

end Onsiteability.Cut
