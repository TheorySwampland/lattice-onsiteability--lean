import Onsiteability.PeriodicMotion

/-! # A translated face has the same propagation bound, including its inverse -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {L j : ℕ} {t m : Site → Region} {A : Finset Site} {u w : U} {f : Site → Site}

theorem Spreads.moved (q : Spreads t A j u) (g : Geometric t)
    (l : LocalEven (A.sup t) u)
    (h : ∀ S ⊆ A, Reindexes w (S.sup t) ((S.image f).sup m))
    (k : ∀ x y, close j x y → Near L j (f x) (f y)) :
    Travels m (A.image f) L j (Onsiteability.act w u) := by
  intro i hi X hx
  obtain ⟨x,ax,rfl⟩ := Finset.mem_image.mp hi
  let D := A.filter (close j x)
  have a : Reindexes w (t x) (m (f x)) := by
    simpa using h {x} (Finset.singleton_subset_iff.mpr ax)
  have b := h D (Finset.filter_subset _ _)
  have c : D.image f ⊆ (A.image f).filter (Near L j (f x)) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨yA,e⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ yA,k x y e⟩
  exact localAlg_mono (Finset.sup_mono c) (a.carries b (q.nearby g l ax) _ hx)

theorem Bidirectional.moved (q : Bidirectional t A j u) (g : Geometric t)
    (h : ∀ S ⊆ A, Reindexes w (S.sup t) ((S.image f).sup m))
    (k : ∀ x y, close j x y → Near L j (f x) (f y)) :
    Mobile m (A.image f) L j (Onsiteability.act w u) := by
  refine ⟨(h _ (Finset.Subset.refl _)).maps q.localEven,
    q.forward.moved g q.localEven h k,?_⟩
  rw [show (Onsiteability.act w u)⁻¹ = Onsiteability.act w u⁻¹ by simp [Onsiteability.act,mul_assoc]]
  exact q.backward.moved g q.localEven.inv h k

theorem Mobile.of_stationary (l : LocalEven (A.sup t) u)
    (h : ∀ x ∈ A, Carries u (t x) (t x)) (k : ∀ x ∈ A, Carries u⁻¹ (t x) (t x)) :
    Mobile t A L 0 u := by
  have y {v : U} (p : ∀ x ∈ A, Carries v (t x) (t x)) : Travels t A L 0 v :=
    fun x hx _ hz ↦ localAlg_mono (Finset.le_sup
      (Finset.mem_filter.mpr ⟨hx,Near.refl _ _ _⟩)) (p x hx _ hz)
  exact ⟨l,y h,y k⟩

theorem Mobile.identity (t : Site → Region) (A : Finset Site) (L j : ℕ) :
    Mobile t A L j 1 := by
  have h : Travels t A L j 1 := by
    intro x hx X hX
    rw [conjugate_one]
    exact localAlg_mono (Finset.le_sup (Finset.mem_filter.mpr ⟨hx,Near.refl _ _ _⟩)) hX
  exact ⟨LocalEven.one _,h,by rw [inv_one]; exact h⟩

theorem Mobile.inv_patch (q : Mobile t A L j u) {B C : Finset Site} (h : B ⊆ A)
    (k : ∀ x ∈ B, ∀ y ∈ A, Near L j x y → y ∈ C) :
    Carries u⁻¹ (B.sup t) (C.sup t) := by
  have v (x) (hx : x ∈ B) : Carries u⁻¹ (t x) (C.sup t) := by
    have d : A.filter (Near L j x) ⊆ C := fun y hy ↦
      k x hx y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
    exact fun _ hm ↦ localAlg_mono (Finset.sup_mono d) (q.backward x (h hx) _ hm)
  exact fun _ hz ↦ localAlg_mono (Finset.sup_le fun _ _ ↦ le_rfl)
    (Carries.aggregate (n := t) (t := fun _ ↦ C.sup t) v _ hz)

end Onsiteability
