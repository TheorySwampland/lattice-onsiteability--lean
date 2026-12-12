import Onsiteability.GridCircuit

/-! # A one-dimensional flow for an ambient torus unitary supported in a network -/

noncomputable section
namespace Onsiteability
open scoped Classical
open CircleNet

variable {A : Finset Site} {t m : Site → Region} {u : U} {L j k : ℕ}

theorem Travels.extend (h : Travels t A L j u) (l : LocalEven (A.sup t) u)
    (g : Separated m) (le : ∀ i ∈ A, t i ≤ m i) : Travels m A L j u := by
  intro x hx X hX
  let T := rest (m x) (t x)
  let B := A.filter (Near L j x)
  have b : x ∈ B := Finset.mem_filter.mpr ⟨hx,Near.refl ..⟩
  have sub : T ≤ m x := ⟨Finset.sdiff_subset,Finset.sdiff_subset⟩
  have d : Disjoint (A.sup t) T := by
    refine Finset.disjoint_sup_left.mpr fun i hi ↦ ?_
    by_cases e : i = x
    · subst i
      exact rest_disjoint _ _
    exact (g _ _ e).mono (le i hi) sub
  have z := (h x hx).sup (Carries.fixed (w := u) (R := T) fun _ h ↦ l.fixes (Prod.disjoint_iff.mp d) h)
  have e : t x ⊔ T = m x := by
    simpa only [inf_eq_right.mpr (le x hx)] using split_rest (m x) (t x)
  rw [e] at z
  exact localAlg_mono (sup_le (Finset.sup_mono_fun (fun i hi ↦ le i (Finset.mem_filter.mp hi).1))
    (sub.trans (Finset.le_sup b))) (z X hX)

theorem Mobile.extend (h : Mobile t A L j u) (g : Separated m) (le : ∀ i ∈ A, t i ≤ m i) :
    Mobile m A L j u :=
  ⟨h.localEven.mono (Finset.sup_mono_fun le),h.forward.extend h.localEven g le,
    h.backward.extend h.localEven.inv g le⟩

theorem Travels.widen (h : Travels t A L j u) (e : j ≤ k) : Travels t A L k u := by
  intro x hx X hX
  refine localAlg_mono (Finset.sup_mono ?_) (h x hx X hX)
  intro y hy
  have a := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨a.1,a.2.widen e⟩

theorem Mobile.widen (h : Mobile t A L j u) (e : j ≤ k) : Mobile t A L k u :=
  ⟨h.localEven,h.forward.widen e,h.backward.widen e⟩

namespace CircleNet
variable {s : CircleNet} {a b e w : ℝ}

theorem Step.travels (h : s.Step L j e) (he : e ≤ w) (y : s.active ⊆ A)
    (l : LocalEven s.whole u) (v : Travels s.n A L j u) : s.Expands u w := by
  intro a b _
  let D := s.slice (a-w) (b+w)
  have z (x) (hx : x ∈ s.slice a b) : Carries u (s.n x) (D.sup s.n) := by
    intro X hX
    obtain ⟨q,k,i,r⟩ := s.mem.mp hx
    have d : Disjoint (A.filter (Near L j x)) (s.active \ D) := by
      refine Finset.disjoint_left.mpr fun t ht m ↦ ?_
      obtain ⟨c,v⟩ := Finset.mem_sdiff.mp m
      obtain ⟨p,hp⟩ := h x q t c (Finset.mem_filter.mp ht).2 k
      obtain ⟨g,d⟩ := abs_le.mp hp
      exact v (s.mem.mpr ⟨c,p,by linarith,by linarith⟩)
    exact remove_exterior (s := s) (s.slice_sub _ _)
      (l.ad_mem (localAlg_mono (Finset.le_sup q) hX)) (v x (y q) _ hX)
      (Prod.disjoint_iff.mpr (s.separated.on_sets d))
  exact fun _ hx ↦ localAlg_mono (Finset.sup_le fun _ _ ↦ le_rfl)
    (Carries.aggregate (n := s.n) (t := fun _ ↦ D.sup s.n) z _ hx)

theorem Step.mobile (h : s.Step L j e) (he : e ≤ w) (y : s.active ⊆ A)
    (l : LocalEven s.whole u) (v : Mobile s.n A L j u) : s.Range u w :=
  ⟨Cut.preserves_even l.2,h.travels he y l v.forward,h.travels he y l.inv v.backward⟩

theorem Step.reads_one {C : Circuit} (h : s.Step L j e) (he : 0 ≤ e)
    (hw : (j:ℝ)*e ≤ w) (p : 9*w ≤ s.period) (hc : ValidCircuit s.n s.active L j C) :
    s.Reads (value C) w 1 :=
  ⟨hc.local_value,h.range he hw hc,fun t ↦ h.ratio_one he hw hc
    (by linarith : t-3*w+3*w ≤ t) (by linarith)⟩

end CircleNet
end Onsiteability
