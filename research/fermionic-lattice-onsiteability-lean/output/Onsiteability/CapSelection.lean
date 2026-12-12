import Onsiteability.ColumnScore

/-! # Selecting whole blocks for a cap without crossing the other endpoint -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {J : Type} [Fintype J] {K : J → Region} {n : Site → Region} {L p R r k : ℕ}
  {y : J → Site} {D : Disk} {d : Cut} {a : ℝ} {A : Finset Site} {u : U} {i : J}

def touched (L p : ℕ) (y : J → Site) (A : Finset Site) : Finset J :=
  Finset.univ.filter fun i ↦ ¬ Disjoint (window L p (y i)) A

theorem mem_touched :
    i ∈ touched L p y A ↔ ∃ x, x ∈ window L p (y i) ∧ x ∈ A := by
  simp only [touched,Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_disjoint_iff]

theorem BlockChart.off (c : BlockChart K n L p y) (sp : Separated n)
    (h : i ∉ touched L p y A) :
    Disjoint (A.sup n ⊔ (touched L p y A).sup K) (K i) := by
  have s : Disjoint (window L p (y i)) A := by
    by_contra e
    exact h (mem_touched.mpr (Finset.not_disjoint_iff.mp e))
  refine disjoint_sup_left.mpr ⟨(Prod.disjoint_iff.mpr (sp.on_sets s.symm)).mono_right
    (c.placed i),Finset.disjoint_sup_left.mpr ?_⟩
  exact fun j hj ↦ c.disjoint j i (fun e ↦ h (e ▸ hj))

theorem BlockChart.selected (c : BlockChart K n L p y) (fit : FitsDisk D L R)
    (sub : d.inside = D.sites 0) (rad : 2*p ≤ R) (pos : 0 < L)
    (h : r+8*(2*p) ≤ k) (m : 2*(k:ℝ) ≤ D.radius) :
    (d.capSites D r a).sup n ⊔ (touched L p y (d.capSites D r a)).sup K ≤
      (D.cap k a).sup n := by
  refine sup_le (Finset.sup_mono (Finset.inter_subset_right.trans (Disk.cap_mono (by omega))))
    (Finset.sup_le fun i hi ↦ (c.placed i).trans (Finset.sup_mono ?_))
  obtain ⟨x,hx,hz⟩ := mem_touched.mp hi
  obtain ⟨u,v⟩ := Finset.mem_inter.mp hz
  rw [sub] at u
  intro z hz
  exact Disk.cap_close v ((fit.down rad).close u (window_subset pos _ _ hz)
    (window_small L p _ _ hx _ hz)) h m

theorem Mobile.fixed_enlargement (q : Mobile n (torus L) L 0 u) (s : A ⊆ torus L)
    (norm : ∀ i, Normalizes u (K i)) (T : Finset J) :
    Normalizes u (A.sup n ⊔ T.sup K) :=
  Normalizes.enlarge (le_antisymm (image_le (q.keeps s)) (le_image (q.inv.keeps s))) norm T

end Onsiteability
