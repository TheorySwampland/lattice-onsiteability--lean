import Onsiteability.BlockBoundary

/-!
# The regional parity of the corrected Majorana word

The calculation is in the full algebra and keeps the sign corrections
of the actual word. It needs no selection of a classical label sector.
-/

noncomputable section
namespace Onsiteability
open Density.Texture SignWord

theorem EndDegree.rotation {R : Region} {u : U} {b : F₂} :
    EndDegree R u (Multiplicative.ofAdd b) ↔ Rotates 1 (regionParity R) u b := by
  change regionParity R * u * (regionParity R)⁻¹ = sg b * u ↔ _
  rw [mul_inv_eq_iff_eq_mul,mul_assoc (sg b)]
  constructor
  · intro e
    exact ⟨Commute.one_right _,congrArg (fun x : U ↦ x.val * (1 : Op)) e⟩
  · rintro ⟨_,h⟩
    rw [OnColumn,mul_one,mul_one] at h
    exact Subtype.ext h

theorem SignWord.product_invariant {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Form ι) (u : ι → U) (a : ι → F₂) (P : U → Prop)
    (one : P 1) (mul : ∀ x y, P x → P y → P (x*y))
    (sign : ∀ i, P (sg i)) (each : ∀ i, P (u i)) : P (product K u a) := by
  suffices ∀ l : List ι, P (ordered K u l a).op from this _
  intro l
  induction l with
  | nil => exact one
  | cons i l ih =>
    rw [step_op]
    refine mul _ _ (sign _) (mul _ _ ?_ ih)
    rcases bit_cases (Multiplicative.ofAdd (a i)) with h|h
    · rw [h,parityPower_one]; exact one
    rw [h,parityPower_odd]; exact each i

namespace Texture
open Cut
variable {T : Type} [AddCommGroup T] [DecidableEq T] [Fintype T]
  {K : T → Region} {f : T → Address}
  (d : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (m : ∀ i, f i ∈ (K i).1)

include m

theorem unit_local (x y : T) (a : Edges T) :
    LocalEven (Finset.univ.sup K) (unit x y f a) := by
  have z (i) : f i ∈ (Finset.univ.sup K).1 :=
    (Finset.le_sup (f := K) (Finset.mem_univ i)).1 (m i)
  exact product_invariant _ _ _ _ (LocalEven.one _) (fun _ _ h k ↦ h.mul k)
    (fun _ ↦ phase_local ..) (fun i ↦ pair_local (z i.2) (z _))

include d

theorem unit_normalizes (x y : T) (a : Edges T) (i : T) :
    Normalizes (unit x y f a) (K i) := by
  have b (j) : Normalizes (majorana (f j)) (K i) := by
    by_cases q : j = i
    · subst j
      exact image_inner (majorana_mem (m i))
    exact Normalizes.odd_external (d j i q) (majorana_mem (m j)) (majorana_odd _)
  exact product_invariant (form x y) (gate x y f) a (fun u ↦ Normalizes u (K i))
    (Normalizes.one _) (fun _ _ h k ↦ h.mul k) (fun _ ↦ image_inner (phase_local _ _).1)
    (fun l ↦ (b l.2).mul (b _))

theorem unit_degree (x y : T) (a : Edges T) (i : T) :
    EndDegree (K i) (unit x y f a) (Multiplicative.ofAdd (incidence x y a i)) := by
  have t (j) : Rotates 1 (regionParity (K i)) (majorana (f j)) (hit i j) := by
    rw [← EndDegree.rotation]
    by_cases h : i = j
    · subst j
      rw [hit,ite_eq_left rfl]
      exact EndDegree.odd_factor (majorana_mem (m i)) (majorana_odd _)
    rw [hit,ite_eq_right h]
    exact EndDegree.separate (d i j h) (majorana_mem (m j))
  have e := unit_rotates x y t a
  have b : ∑ j, hit i j * incidence x y a j = incidence x y a i := by
    simp [hit]
  rw [b] at e
  exact EndDegree.rotation.mpr e

end Texture
end Onsiteability
