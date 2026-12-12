import Onsiteability.BeltIndex

/-!
# The original propagation predicate on a circle

Spreads permits a local representative in a larger ambient algebra.
Inside a finite invariant patch the graded commutant eliminates all
addresses outside the required arc, including any ambient spectators.
-/

namespace Onsiteability.CircleNet
open Cut

variable {s : CircleNet} {D : Finset Site} {T : Region} {X : Op} {u : U} {m r : ℕ}
  {e w : ℝ}

theorem remove_exterior (d : D ⊆ s.active) (hx : X ∈ localAlg s.whole)
    (hy : X ∈ localAlg T) (ht : Disjoint T ((s.active \ D).sup s.n)) :
    X ∈ localAlg (D.sup s.n) := by
  have ds := Prod.disjoint_iff.mpr (s.separated.on_sets
    (show Disjoint D (s.active \ D) from Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp hb).2 ha))
  have eq : D.sup s.n ⊔ (s.active \ D).sup s.n = s.whole := by
    rw [← Finset.sup_union,Finset.union_sdiff_of_subset d]
    rfl
  rw [← local_relative ds,mem_relative,eq]
  exact ⟨hx,fun Y hh ↦ local_pair ht Y hh X hy⟩

theorem Step.moved (h : s.Step 0 m e) (he : e ≤ w) {a b : ℝ} {x y : Site}
    (hx : x ∈ s.slice a b) (hy : y ∈ s.active) (hc : close m x y) :
    y ∈ s.slice (a-w) (b+w) := by
  obtain ⟨a',k,p,q⟩ := s.mem.mp hx
  have j : Near 0 m x y := ⟨0,by rw [show shift 0 0 = 0 by simp [shift],add_zero]; exact hc⟩
  obtain ⟨i,hi⟩ := h x a' y hy j k
  obtain ⟨l,r⟩ := abs_le.mp hi
  exact s.mem.mpr ⟨hy,i,by linarith,by linarith⟩

theorem Step.propagate (h : s.Step 0 m e) (he : e ≤ w)
    (hg : Geometric s.n) (hu : LocalEven s.whole u) (hp : Spreads s.n s.active m u) :
    s.Expands u w := by
  intro a b _
  let F := s.slice (a-w) (b+w)
  have ht (i : Site) (hi : i ∈ s.slice a b) : Carries u (s.n i) (F.sup s.n) := by
    intro X hx
    have m₁ := s.slice_sub _ _ hi
    obtain ⟨T,hT,hm⟩ := hp i m₁ X hx
    have v : conjugate u X ∈ localAlg s.whole :=
      hu.ad_mem (localAlg_mono (Finset.le_sup m₁) hx)
    have r : Located (fun y ↦ ¬close m i y) ((s.active \ F).sup s.n) := by
      refine hg.located_sup (fun y hy hc ↦ ?_)
      obtain ⟨ha,hf⟩ := Finset.mem_sdiff.mp hy
      exact hf (h.moved he hi ha hc)
    apply remove_exterior (s := s) (s.slice_sub _ _) v hm
    exact Prod.disjoint_iff.mpr
      ⟨Finset.disjoint_left.mpr fun z hz hz' ↦ r.1 z hz' (hT.1 z hz),
        Finset.disjoint_left.mpr fun z hz hz' ↦ r.2 z hz' (hT.2 z hz)⟩
  intro X hx
  have k := Carries.aggregate (A := s.slice a b) (n := s.n) (t := fun _ ↦ F.sup s.n) ht X hx
  exact localAlg_mono (Finset.sup_le fun _ _ ↦ le_rfl) k

theorem Step.qca (h : s.Step 0 (r*r) e) (he : e ≤ w)
    (hg : Geometric s.n) (hu : DiskQCA s.n s.active r u) : s.Range u w := by
  have hx := hu.1.localEven
  exact ⟨preserves_even hx.2,h.propagate he hg hx hu.2.1,h.propagate he hg hx.inv hu.2.2⟩

end Onsiteability.CircleNet
