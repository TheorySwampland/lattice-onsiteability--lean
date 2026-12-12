import Onsiteability.OddCyclic

/-!
# Trimming a signed word around a change of input

Both words may act nontrivially away from the chosen list. The remaining
operators cancel around a middle operator when their bits agree and the
active remote factors commute with that operator.
-/

noncomputable section
namespace Onsiteability.SignWord
open Density.Texture

variable {ι : Type} [DecidableEq ι] {K : Form ι} {u : ι → U}

def front (K : Form ι) (u : ι → U) (a : ι → F₂) (i : ι) :=
  sg (K (Pi.single i (a i)) (Function.update a i 0)) *
    parityPower (u i) (Multiplicative.ofAdd (a i))

def scan (K : Form ι) (u : ι → U) : List ι → (ι → F₂) → U
  | [],_ => 1
  | i::l,a => front K u a i * scan K u l (Function.update a i 0)

theorem front_local {R : Region} {i : ι} (l : LocalEven R (u i)) (a : ι → F₂) :
    LocalEven R (front K u a i) :=
  (phase_local R _).mul (OddEndpoint.power_local l _)

theorem scan_local {R : Region} {l : List ι} (h : ∀ i ∈ l, LocalEven R (u i)) (a : ι → F₂) :
    LocalEven R (scan K u l a) := by
  induction l generalizing a with
  | nil => exact LocalEven.one _
  | cons i l ih =>
    exact (front_local (h i (List.mem_cons_self ..)) a).mul
      (ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj)) _)

theorem ordered_comm {v : U} {a : ι → F₂} (l : List ι)
    (h : ∀ i, a i ≠ 0 → Commute (u i) v) : Commute (ordered K u l a).op v := by
  induction l with
  | nil => exact Commute.one_left _
  | cons i l ih =>
    rw [step_op]
    apply (sg_comm _ _).mul_left
    apply Commute.mul_left _ ih
    rcases cases_bit (a i) with e|e
    · rw [e]
      exact Commute.one_left _
    · rw [e]
      exact h i (e ▸ one_ne_zero)

variable [Fintype ι]

theorem Relations.front_step (h : Relations K u) (a : ι → F₂) (i : ι) :
    product K u a = front K u a i * product K u (Function.update a i 0) := by
  have y : Pi.single i (a i) + Function.update a i 0 = a := by
    funext j
    by_cases e : j = i
    · subst j; simp
    simp [e]
  have z : product K u (Pi.single i (a i)) = parityPower (u i) (Multiplicative.ofAdd (a i)) := by
    rcases cases_bit (a i) with e|e
    · rw [e,Pi.single_zero,product_zero]
      rfl
    · rw [e]
      exact h.single i
  rw [front,← z,mul_assoc,h.product_mul,y,← mul_assoc,sg_sq,one_mul]

theorem Relations.trim (h : Relations K u) {v : U} (l : List ι) (a b : ι → F₂)
    (out : ∀ i, i ∉ l → a i = b i ∧ (a i ≠ 0 → Commute (u i) v)) :
    product K u a * v * (product K u b)⁻¹ = scan K u l a * v * (scan K u l b)⁻¹ := by
  induction l generalizing a b with
  | nil =>
    have e : a = b := funext fun i ↦ (out i (by simp)).1
    have c : Commute (product K u a) v := ordered_comm _ (fun i ↦ (out i (by simp)).2)
    rw [← e,c.eq,mul_inv_cancel_right,scan,one_mul,inv_one,mul_one]
  | cons i l ih =>
    have u := ih (Function.update a i 0) (Function.update b i 0) (fun j hj ↦ by
      by_cases m : j = i
      · subst j; simp
      rw [Function.update_of_ne m,Function.update_of_ne m]
      exact out j (by simp [m,hj]))
    rw [h.front_step a i,h.front_step b i,scan,scan,mul_inv_rev,mul_inv_rev]
    simp only [mul_assoc] at u ⊢
    rw [← mul_assoc v,← mul_assoc _ _ (front _ _ b i)⁻¹,u]
    simp only [mul_assoc]

end Onsiteability.SignWord
