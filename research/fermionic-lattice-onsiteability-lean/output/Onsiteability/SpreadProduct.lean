import Onsiteability.BeltNormal

/-!
# Propagation under composition on the full graded patch

A nearby representative of an element of the patch can first be cut down
to the actual nearby factors of that patch. This is the step needed before
applying the next local map.
-/

namespace Onsiteability
open scoped Classical

variable {n : Site → Region} {A : Finset Site} {u v : U} {j k : ℕ}

theorem close_add {x y z : Site} (a : close j x y) (b : close k y z) :
    close (j+k) x z := by
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  constructor <;> omega

theorem Spreads.nearby (h : Spreads n A j u) (g : Geometric n)
    (hu : LocalEven (A.sup n) u) {x : Site} (hx : x ∈ A) :
    Carries u (n x) ((A.filter (close j x)).sup n) := by
  intro X hX
  let D := A.filter (close j x)
  have d : D ⊆ A := Finset.filter_subset _ _
  have hd : Disjoint D (A \ D) :=
    Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp hb).2 ha
  have ds := Prod.disjoint_iff.mpr (g.separated.on_sets hd)
  have eq : D.sup n ⊔ (A \ D).sup n = A.sup n := by rw [← Finset.sup_union,Finset.union_sdiff_of_subset d]
  obtain ⟨T,hT,hy⟩ := h x hx X hX
  have e : Located (fun y ↦ ¬ close j x y) ((A \ D).sup n) := by
    refine g.located_sup (fun y hy hc ↦ ?_)
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hy
    exact b (Finset.mem_filter.mpr ⟨a,hc⟩)
  have ht : Disjoint T ((A \ D).sup n) := Prod.disjoint_iff.mpr
    ⟨Finset.disjoint_left.mpr fun z hz hz' ↦ e.1 z hz' (hT.1 z hz),
      Finset.disjoint_left.mpr fun z hz hz' ↦ e.2 z hz' (hT.2 z hz)⟩
  change conjugate u X ∈ localAlg (D.sup n)
  rw [← Cut.local_relative ds,Cut.mem_relative,eq]
  exact ⟨hu.ad_mem (localAlg_mono (Finset.le_sup hx) hX),
    fun Y hY ↦ Cut.local_pair ht Y hY _ hy⟩

theorem Spreads.compose (h : Spreads n A k u) (f : Spreads n A j v)
    (g : Geometric n) (hu : LocalEven (A.sup n) u) (hv : LocalEven (A.sup n) v) :
    Spreads n A (j+k) (u*v) := by
  intro x hx X hX
  let D := A.filter (close j x)
  let E := A.filter (close (j+k) x)
  have t (y : Site) (hy : y ∈ D) : Carries u (n y) (E.sup n) := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
    have e : A.filter (close k y) ⊆ E := by
      intro z hz
      obtain ⟨m,l⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨m,close_add b l⟩
    exact fun Y hY ↦ localAlg_mono (Finset.sup_mono e) (h.nearby g hu a Y hY)
  refine ⟨E.sup n,g.located_sup (fun _ hy ↦ (Finset.mem_filter.mp hy).2),?_⟩
  rw [conjugate_mul]
  have p := Carries.aggregate (A := D) (n := n) (t := fun _ ↦ E.sup n) t _
    (f.nearby g hv hx X hX)
  exact localAlg_mono (Finset.sup_le fun _ _ ↦ le_rfl) p

theorem Spreads.shrink (h : Spreads n A j u) {D : Finset Site} (d : D ⊆ A) : Spreads n D j u :=
  fun _ hx ↦ h _ (d hx)

theorem Spreads.widen (h : Spreads n A j u) (e : j ≤ k) : Spreads n A k u := by
  intro x hx X hX
  obtain ⟨T,ht,hy⟩ := h _ hx _ hX
  have inc {y} (p : close j x y) : close k x y := ⟨p.1.trans e,p.2.trans e⟩
  exact ⟨T,⟨fun _ hz ↦ inc (ht.1 _ hz),fun _ hz ↦ inc (ht.2 _ hz)⟩,hy⟩

end Onsiteability
