import Onsiteability.SignedMajorana

/-! # Lifting any site permutation on one real axis, including its signs -/

noncomputable section
namespace Onsiteability.Majorana

variable {A : Finset Site} {f : Site → Address} {σ : Equiv.Perm (↥A)}
  {u : U} {k : ℕ}

theorem signed_swap (hf : ∀ i, (f i).1 = i) (x y : ↥A) (e : x ≠ y) :
    ∃ u : U, LocalEven (A.sup (sites f)) u ∧ Shifts A f u (Equiv.swap x y) := by
  have d : f x.val ≠ f y.val := by
    intro t
    have p := congrArg Prod.fst t
    rw [hf,hf] at p
    exact e (Subtype.ext p)
  have loc := rotation_local d
  have g := (geometric hf).separated
  refine ⟨rotation d,loc.mono (sup_le (Finset.le_sup (f := sites f) x.property)
    (Finset.le_sup (f := sites f) y.property)),fun z ↦ ⟨?_,rotate_second d _⟩⟩
  by_cases a : z = x
  · subst z
    rw [Equiv.swap_apply_left]
    exact Or.inr (rotate_left d)
  by_cases b : z = y
  · subst z
    rw [Equiv.swap_apply_right]
    exact Or.inl (rotate_right d)
  rw [Equiv.swap_apply_of_ne_of_ne a b]
  have sep : Disjoint (sites f x.val ⊔ sites f y.val) (sites f z.val) :=
    disjoint_sup_left.mpr ⟨g _ _ (fun h ↦ a (Subtype.ext h.symm)),g _ _ (fun h ↦ b (Subtype.ext h.symm))⟩
  exact Or.inl (loc.fixes (Prod.disjoint_iff.mp sep) (first_mem _))

theorem signed_permutation (hf : ∀ i, (f i).1 = i) (σ : Equiv.Perm (↥A)) :
    ∃ u : U, LocalEven (A.sup (sites f)) u ∧ Shifts A f u σ := by
  classical
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    exact ⟨1,LocalEven.one _,fun _ ↦ ⟨Or.inl (conjugate_one _),conjugate_one _⟩⟩
  | swap_mul _ x y e ih =>
    obtain ⟨u,l,z⟩ := ih
    obtain ⟨v,m,w⟩ := signed_swap hf x y e
    exact ⟨v*u,m.mul l,w.mul z⟩

theorem Shifts.spreads (a : Shifts A f u σ) (hf : ∀ i, (f i).1 = i)
    (h : ∀ x : ↥A, close k x.val (σ x).val) : Spreads (sites f) A k u := by
  intro j hj X hx
  let x : ↥A := ⟨j,hj⟩
  let t := sites f
  have g := geometric hf
  have l : Located (close k j) (t j) := by
    have m : close k j j := by simp [close]
    exact ⟨fun y hy ↦ ((g j).1 y hy).symm ▸ m,fun y hy ↦ ((g j).2 y hy).symm ▸ m⟩
  have q : Located (close k j) (t (σ x).val) :=
    ⟨fun y hy ↦ ((g _).1 y hy).symm ▸ h x,fun y hy ↦ ((g _).2 y hy).symm ▸ h x⟩
  refine ⟨_,l.sup q,carries_port (x := f j) ?_ ?_ X hx⟩
  · exact (a x).1.mem (localAlg_mono le_sup_right (first_mem _))
  · rw [(a x).2]
    exact localAlg_mono le_sup_left (second_mem _)

theorem Shifts.propagation (a : Shifts A f u σ) (hf : ∀ i, (f i).1 = i)
    (l : LocalEven (A.sup (sites f)) u) (h : ∀ x : ↥A, close k x.val (σ x).val) :
    Bidirectional (sites f) A k u := by
  refine ⟨l,a.spreads hf h,a.inverse.spreads hf (fun x ↦ close_rev ?_)⟩
  simpa only [Permutes.cancel] using h (σ⁻¹ x)

end Onsiteability.Majorana
