import Onsiteability.SignProduct

/-!
# Assigning the inversion signs to individual gates

The sign on an edge reads only the corresponding row of the form, on
the part of the edge field still to come in the chosen order. No global
label is needed to evaluate a sparse row.
-/

noncomputable section
namespace Onsiteability.SignWord
open Density.Texture
variable {ι : Type} [DecidableEq ι] (K : Form ι) (u : ι → U)

def later (i : ι) : List ι → List ι
  | [] => []
  | j :: l => if i = j then l else later i l

def correction (l : List ι) (i : ι) (a : ι → F₂) : F₂ :=
  K (Pi.single i (a i)) (ordered K u (later i l) a).bits

/-- The sign is part of the gate. -/
def corrected (l : List ι) (i : ι) (a : ι → F₂) : U :=
  sg (correction K u l i a) * parityPower (u i) (Multiplicative.ofAdd (a i))

theorem corrected_prod {l : List ι} (hn : l.Nodup) (a : ι → F₂) :
    (l.map fun i ↦ corrected K u l i a).prod = (ordered K u l a).op := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have he : (l.map fun j ↦ corrected K u (i::l) j a) = l.map fun j ↦ corrected K u l j a := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp only [corrected,correction,later,ite_eq_right hji]
    rw [List.map_cons,List.prod_cons,he,ih hn,step_op,corrected,correction,later,
      ite_eq_left rfl,mul_assoc]

theorem bits_congr (l : List ι) {a b : ι → F₂} {i : ι} (hi : a i = b i) :
    (ordered K u l a).bits i = (ordered K u l b).bits i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [ordered_cons,ordered_cons,Signed.bits_mul,Signed.bits_mul,Pi.add_apply,Pi.add_apply,ih]
    change (Pi.single j (a j) : ι → F₂) i + _ = (Pi.single j (b j) : ι → F₂) i + _
    by_cases h : i = j
    · subst j
      rw [hi]
    · simp [h]

theorem corrected_congr {l : List ι} {a b : ι → F₂} {i : ι}
    (hi : a i = b i) (hk : ∀ z w, (∀ j, a j = b j → z j = w j) → K (atom i) z = K (atom i) w) :
    corrected K u l i a = corrected K u l i b := by
  unfold corrected correction
  rw [hi]
  have he := hk (ordered K u (later i l) a).bits (ordered K u (later i l) b).bits
    (fun _ ↦ bits_congr K u _)
  rcases cases_bit (b i) with h | h
  · simp [h]
  · rw [h,show Pi.single i (1 : F₂) = atom i from rfl,he]

theorem corrected_local {S : Region} {i : ι} (h : LocalEven S (u i)) (l : List ι)
    (a : ι → F₂) : LocalEven S (corrected K u l i a) :=
  (phase_local S _).mul (OddEndpoint.power_local h _)

theorem corrected_commute {P : Op} {i : ι} (h : Commute (u i).val P) (l : List ι)
    (a : ι → F₂) : Commute (corrected K u l i a).val P := by
  have hp : Commute (parityPower (u i) (Multiplicative.ofAdd (a i))).val P := by
    rcases bit_cases (Multiplicative.ofAdd (a i)) with e | e
    · rw [e,parityPower_one]
      exact Commute.one_left _
    · rw [e,parityPower_odd]
      exact h
  exact (scalar_comm (sign (correction K u l i a)) P).mul_left hp

end Onsiteability.SignWord
