import Onsiteability.BackgroundBlock

/-! # Scheduling a constant-assignment block operator on an enlarged active set -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {R S : Region}
  {p : Resolution R I} {K : J → Region} {u v w : U} {F H : I → U} {a b : I → J → F₂}
variable {n : Site → Region} {L r k : ℕ} {A T S₀ : Finset Site} {y : J → Site}

structure BlockChart (K : J → Region) (n : Site → Region) (L k : ℕ) (y : J → Site) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  injective : Function.Injective (fun i ↦ wrap L (y i))
  placed : ∀ i, K i ≤ (window L k (y i)).sup n

namespace BlockChart
variable (chart : BlockChart K n L k y)
include chart

theorem constant (e : Disjoint (Finset.univ.sup K) R) (pos : 0 < L) (color : 2*k+1 ∣ L)
    (v : J → U) (h : ∀ i, LocalEven (K i) (v i)) (off : ∀ i, ¬window L k (y i) ⊆ T → v i = 1) :
    NeutralOn p K n T L (coloringBound k) (Parallel.over Finset.univ v) := by
  let key := fun i ↦ wrap (2*k+1) (y i)
  let g : J → Gate := fun i ↦ ⟨window L k (y i),v i⟩
  have valid : ValidCircuit n (torus L) L (coloringBound k) (schedule (box k) key g) := by
    apply schedule_valid _ _ _ (le_max_right ..)
    · intro i
      exact ⟨window_nonempty ..,Finset.coe_subset.mpr (window_subset pos _ _),
        fun _ hx _ hy ↦ (window_small L k _ _ hx _ hy).widen (le_max_left ..),
        (h i).mono (chart.placed i)⟩
    exact fun i j a ↦ window_disjoint color (chart.injective.ne a)
  have z := Neutral.scheduled (box k) key g
    (fun i ↦ Profile.const p e (BlockAction.single chart.disjoint i (h i)))
  refine ⟨_,cutoff_valid valid T,z.cut _,?_⟩
  rw [schedule_drop _ _ _ off,schedule_value]
  exact disjoint_order _ (order_perm _ _ (fun i ↦ wrap_mem (by omega : 0 < 2*k+1) _))
    v chart.disjoint h

theorem background (e : Disjoint (Finset.univ.sup K) R) (pos : 0 < L)
    (color : 2*k+1 ∣ L) (sep : Separated n) (act : BlockAction K u 0)
    (m : LocalEven (A.sup n) u) (t : T.Nonempty)
    (room : ∀ x ∈ A, window L (2*k) x ⊆ T) :
    NeutralOn p K n T L (1 + coloringBound k) u := by
  have d (i : J) (l : ¬window L k (y i) ⊆ T) : AgreesOn u 1 (K i) := by
    have v : Disjoint A (window L k (y i)) := by
      refine Finset.disjoint_left.mpr fun x hx w ↦ l ?_
      intro z hz
      exact room x hx ((window_small L k (y i) _ w _ hz).window_mem (window_subset pos _ _ hz))
    intro X hx
    rw [conjugate_one]
    exact m.fixes (sep.on_sets v) (localAlg_mono (chart.placed i) hx)
  obtain ⟨v,z,h,b,f⟩ := act.active chart.disjoint _ d
  rw [f]
  exact (NeutralOn.phase_gate p e n L t z).mul (chart.constant e pos color v h b)

end BlockChart

end Onsiteability
