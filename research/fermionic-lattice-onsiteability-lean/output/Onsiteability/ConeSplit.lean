import Onsiteability.SlotPath

/-!
# Exact factorization along a causal cone

Move a gate to the right only if it misses the entire support of the
left factor accumulated so far. This avoids conjugating individual gates
and retains both depths, even if the two final arenas overlap.
-/

noncomputable section
namespace Onsiteability

variable {n : Site → Region} {S T D : Finset Site} {L r : ℕ}
  {l : Layer} {C : Circuit} {A : ℕ → Finset Site}

theorem ValidLayer.split_cone (h : ValidLayer n S L r l) (hs : Separated n)
    (hd : Surrounds L r S T D) :
    ∃ p q : Layer, ValidLayer n D L r p ∧ ValidLayer n (S \ T : Finset Site) L r q ∧
      layerValue l = layerValue p * layerValue q := by
  let f := fun g : Gate ↦ decide (g.support ⊆ D)
  refine ⟨l.filter f,l.filter (fun g ↦ !f g),⟨h.1.filter _,?_⟩,⟨h.1.filter _,?_⟩,?_⟩
  · intro g hg
    obtain ⟨hm,he⟩ := List.mem_filter.mp hg
    have k := h.2 _ hm
    exact ⟨k.1,Finset.coe_subset.mpr (of_decide_eq_true he),k.2.2⟩
  · intro g hg
    obtain ⟨hm,he⟩ := List.mem_filter.mp hg
    have k := h.2 _ hm
    refine ⟨k.1,Finset.coe_subset.mpr (fun x hx ↦ Finset.mem_sdiff.mpr ⟨k.2.1 hx,?_⟩),k.2.2⟩
    intro ht
    have sub : g.support ⊆ D := fun y hy ↦ hd x ht y (k.2.1 hy) (k.2.2.1 x hx y hy)
    simp [f,sub] at he
  · rw [h.value_perm hs (List.filter_append_perm f l).symm]
    simp only [layerValue,List.map_append,List.prod_append]

theorem LightCone.initial (h : LightCone L r S D C.length A) :
    A 0 ⊆ A C.length := by
  suffices ∀ i, i ≤ C.length → A 0 ⊆ A i from this _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ ↦ Finset.Subset.refl _
  | succ i ih =>
    intro hi
    exact Finset.Subset.trans (ih (Nat.le_of_succ_le hi)) (h.2 i hi).1

theorem ValidCircuit.split_cone (h : ValidCircuit n S L r C) (hs : Separated n)
    (hc : LightCone L r S D C.length A) :
    ∃ P Q : Circuit, P.length = C.length ∧ Q.length = C.length ∧
      ValidCircuit n (A C.length) L r P ∧ ValidCircuit n (S \ A 0 : Finset Site) L r Q ∧
      value C = value P * value Q := by
  induction C with
  | nil =>
    refine ⟨[],[],rfl,rfl,⟨by simp,by simp⟩,⟨by simp,by simp⟩,?_⟩
    simp [value]
  | cons l C ih =>
    have h' : ValidCircuit n S L r C :=
      ⟨(Nat.le_succ _).trans h.1,fun k hk ↦ h.2 _ (List.mem_cons_of_mem _ hk)⟩
    have hc' : LightCone L r S D C.length A :=
      ⟨fun i hi ↦ hc.1 i (Nat.le_succ_of_le hi),fun i hi ↦ hc.2 i (Nat.lt_succ_of_lt hi)⟩
    obtain ⟨P,Q,ep,eq,hp,hq,v⟩ := ih h' hc'
    obtain ⟨sub,near⟩ := hc.2 C.length (Nat.lt_succ_self _)
    obtain ⟨p,q,vl,vr,ev⟩ := (h.2 l (List.mem_cons_self ..)).split_cone hs near
    have vl' := hp.enlarge (Finset.coe_subset.mpr sub)
    have vr' := vr.enlarge (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hc'.initial))
    have comm := vr.local_value.commute hp.local_value
      (hs.on_sets (Finset.sdiff_disjoint))
    refine ⟨p :: P,q :: Q,by simp [ep],by simp [eq],
      ⟨by simpa [ep] using h.1,?_⟩,⟨by simpa [eq] using h.1,?_⟩,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hm
      · exact vl
      · exact vl'.2 _ hm
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hm
      · exact vr'
      · exact hq.2 _ hm
    · change layerValue l * value C = layerValue p * value P * (layerValue q * value Q)
      rw [ev,v,mul_assoc,← mul_assoc (layerValue q),comm.eq]
      simp only [mul_assoc]

end Onsiteability
