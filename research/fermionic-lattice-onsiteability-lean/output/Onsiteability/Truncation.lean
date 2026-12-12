import Onsiteability.PlainReference

/-! # Exact stabilization of every raw cutoff inside a fixed box -/

noncomputable section
namespace Onsiteability

theorem placed_filter {c : Cell} {L : ℕ} {A D : Finset Site} (h : A ⊆ D)
    (l : List (Pattern c)) :
    (placed L D l).filter (retained A) = placed L A l := by
  unfold placed
  rw [List.filter_filter]
  apply List.filter_congr
  intro g _
  by_cases e : g.1.Nonempty ∧ g.1 ⊆ A
  · simp [retained,e.1,e.2,e.2.trans h]
  · have u : retained A g = false := decide_eq_false e
    simp [u]

theorem cutoff_agree_subset {c : Cell} {r : Rule c} {L M N a k : ℕ} {C C' : Circuit}
    (hv : ValidCircuit c.net (torus L) L N C) (he : raw C = instantiate L r)
    (hv' : ValidCircuit c.net (torus M) M N C') (he' : raw C' = instantiate M r)
    (ha : FitsBox r a) (hL : Room c.q a k L) (hM : Room c.q a k M)
    {A : Finset Site} (h : A ⊆ box k) : value (cutoff A C) = value (cutoff A C') := by
  apply Subtype.ext
  rw [entries_value,entries_value,cutoff_entries hv he,cutoff_entries hv' he',List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro l hl
  have p := (placed_perm hL (ha l hl)).trans (placed_perm hM (ha l hl)).symm
  have q := p.filter (retained A)
  rw [placed_filter h,placed_filter h] at q
  apply (q.map Prod.snd).prod_eq'
  apply entries_commute c.separated (cutoff_valid hv A)
  rw [cutoff_entries hv he]
  exact List.mem_map.mpr ⟨l,hl,rfl⟩

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.truncated_stable (h : Admissible e f) (s : Section e) (k : ℕ) :
    ∃ n, ∀ L M, Compatible f.cell.q n L → Compatible f.cell.q n M →
      ∀ A : Finset Site, A ⊆ box k →
        (∀ g, value (f.truncated s L A g) = value (f.truncated s M A g)) ∧
        f.theta s L A = f.theta s M A := by
  classical
  let _ := Fintype.ofFinite B
  obtain ⟨m,r,H⟩ := h
  choose a ha using fun g ↦ fitsBox_exists (f.rule (lift s g))
  choose t ht using fun g ↦ space_for f.cell.q (a g) k f.cell.positive
  let n := max m (Finset.univ.sup t)
  have low (L : ℕ) (hL : Compatible f.cell.q n L) :
      Compatible f.cell.q m L ∧ ∀ g, Room f.cell.q (a g) k L := by
    obtain ⟨x,y⟩ := max_le_iff.mp hL.2.1
    exact ⟨⟨hL.1,x,hL.2.2⟩,fun g ↦ ht g L ⟨hL.1,(Finset.le_sup (f := t)
      (Finset.mem_univ g)).trans y,hL.2.2⟩⟩
  refine ⟨n,fun L M hL hM A hA ↦ ?_⟩
  obtain ⟨x,u⟩ := low L hL
  obtain ⟨y,v⟩ := low M hM
  have z (g : B) : value (f.truncated s L A g) = value (f.truncated s M A g) := by
    by_cases e : g = 1
    · simp [e]
    obtain ⟨e₁,t₁⟩ := (H L x).1 (lift s g)
    obtain ⟨e₂,t₂⟩ := (H M y).1 (lift s g)
    rw [Family.truncated,Family.truncated,ite_eq_right e,ite_eq_right e]
    exact cutoff_agree_subset t₁ e₁ t₂ e₂ (ha g) (u g) (v g) hA
  exact ⟨z,congrArg (defect s (regionParity (A.sup f.cell.net))) (funext z)⟩

theorem Admissible.stable_reference (h : Admissible e f) (s : Section e) :
    ∃ k : ℕ, ∀ D : Disk, ∃ N : ℕ, ∀ L, Compatible f.cell.q N L →
      FitsDisk D L k ∧
      (∀ g, ValidCircuit f.cell.net (D.sites 0) 0 (margin k) (f.truncated s L (D.sites 0) g)) ∧
      (f.plain s L D).Agrees D (margin k) f s ∧
      ∀ M, Compatible f.cell.q N M → f.theta s L (D.sites 0) = f.theta s M (D.sites 0) := by
  obtain ⟨k,H⟩ := h.plain_reference s
  refine ⟨k,fun D ↦ ?_⟩
  obtain ⟨a,ha⟩ := H D
  obtain ⟨b,hb⟩ := within_box (D.sites 0)
  obtain ⟨m,hm⟩ := h.truncated_stable s b
  refine ⟨max a m,fun L hl ↦ ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp hl.2.1
  obtain ⟨f,g,z⟩ := ha L ⟨hl.1,x,hl.2.2⟩
  exact ⟨f,g,z,fun M ht ↦ (hm L M ⟨hl.1,y,hl.2.2⟩
    ⟨ht.1,(max_le_iff.mp ht.2.1).2,ht.2.2⟩ _ hb).2⟩

end Onsiteability
