import Onsiteability.ResetSchedule

/-! # Only active blocks and an exact phase remain at the constant assignment -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {R S : Region}
  {p : Resolution R I} {K : J → Region} {u v w : U} {F H : I → U} {a b : I → J → F₂}
variable {n : Site → Region} {L r k : ℕ} {A T S₀ : Finset Site} {y : J → Site}

theorem BlockAction.scalar (K : J → Region) (z : Phase) : BlockAction K (phase z) 0 :=
  ⟨phase_local _ _,fun j ↦ image_inner (phase_local (K j) z).1,
    fun j ↦ EndDegree.even (phase_local (K j) z)⟩

theorem BlockAction.single (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (i : J) (h : LocalEven (K i) u) : BlockAction K u 0 := by
  refine ⟨h.mono (Finset.le_sup (Finset.mem_univ i)),fun j ↦ ?_,fun j ↦ ?_⟩
  · by_cases f : i = j
    · subst j
      exact image_inner h.1
    exact Normalizes.disjoint h (d i j f)
  by_cases f : j = i
  · subst j
    exact EndDegree.even h
  exact EndDegree.separate (d j i f) h.1

theorem BlockAction.active (h : BlockAction K u 0)
    (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (f : J → Prop) (off : ∀ i, ¬f i → AgreesOn u 1 (K i)) :
    ∃ (v : J → U) (z : Phase), (∀ i, LocalEven (K i) (v i)) ∧
      (∀ i, ¬f i → v i = 1) ∧ u = phase z * Parallel.over Finset.univ v := by
  let v (i : J) := if f i then Piece.unitary (K i) u else 1
  have q (i) : LocalEven (K i) (v i) ∧ AgreesOn u (v i) (K i) := by
    by_cases p : f i
    · rw [show v i = _ from ite_eq_left p]
      exact (h.even_blocks d).1 i
    rw [show v i = _ from ite_eq_right p]
    exact ⟨LocalEven.one _,off i p⟩
  have t (i) (_ : i ∈ Finset.univ) := (q i).1
  have y : AgreesOn u (Parallel.over Finset.univ v) (Finset.univ.sup K) := by
    refine AgreesOn.family fun i hi X hx ↦ ?_
    exact ((q i).2 X hx).trans
      (Parallel.on_one (fun i _ j _ ↦ d i j) t hi X hx).symm
  obtain ⟨z,r⟩ := scalar_of_equal_ad h.localEven (Parallel.local_over t) y
  exact ⟨v,z,fun i ↦ (q i).1,fun _ hi ↦ ite_eq_right hi,r⟩

theorem NeutralOn.phase_gate (p : Resolution R I) (d : Disjoint (Finset.univ.sup K) R)
    (n : Site → Region) (L : ℕ) (m : A.Nonempty) (z : Phase) :
    NeutralOn p K n A L 1 (phase z) := by
  obtain ⟨i,t⟩ := m
  let g : Gate := ⟨{i},phase z⟩
  refine ⟨[[g]],⟨le_rfl,fun l hl ↦ ?_⟩,fun l hl a ha ↦ ?_,by simp [value,layerValue,g]⟩
  · obtain rfl := List.mem_singleton.mp hl
    refine ⟨by simp,fun a ha ↦ ?_⟩
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨Finset.singleton_nonempty _,Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr t),
      fun x hx y hy ↦ ?_,phase_local _ z⟩
    rw [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy]
    exact Near.refl ..
  obtain rfl := List.mem_singleton.mp hl
  obtain rfl := List.mem_singleton.mp ha
  exact Profile.const p d (BlockAction.scalar K z)

end Onsiteability
