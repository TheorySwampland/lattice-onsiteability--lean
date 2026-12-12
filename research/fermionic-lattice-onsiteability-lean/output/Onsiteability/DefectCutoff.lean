import Onsiteability.Truncation
import Onsiteability.PatchCone
import Onsiteability.DoublePatch

/-!
# The defect of the raw physical gate cutoff

Keep the regional parity on the right. Its conjugation is determined
on all inputs of the subregion, including the odd inputs.
-/

noncomputable section
namespace Onsiteability

variable {A T S : Finset Site} {m r : ℕ}

theorem cutoff_nested (h : A ⊆ T) (C : Circuit) : cutoff A (cutoff T C) = cutoff A C := by
  unfold cutoff
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  dsimp only [Function.comp_apply]
  rw [List.filter_filter]
  apply List.filter_congr
  intro g _
  by_cases e : g.support ⊆ A
  · simp [e,e.trans h]
  · simp [e]

theorem ValidCircuit.chain {n : Site → Region} {L : ℕ} {C P : Circuit}
    (a : ValidCircuit n A L m C) (b : ValidCircuit n A L r P) :
    ValidCircuit n A L (m+r) (C ++ P) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add a.1 b.1,?_⟩
  intro l hl
  rcases List.mem_append.mp hl with h|h
  · exact (a.2 _ h).mono (Nat.le_add_right _ _)
  · exact (b.2 _ h).mono (Nat.le_add_left _ _)

theorem local_parity_input {n : Site → Region} {X : Op} (hx : X ∈ localAlg (S.sup n)) (b : Bit) :
    ∃ Y ∈ localAlg (S.sup n), ∀ A : Finset Site, S ⊆ A →
      conjugate (parityPower (regionParity (A.sup n)) b)⁻¹ X = Y := by
  rcases bit_cases b with rfl|rfl
  · exact ⟨X,hx,fun _ _ ↦ by rw [parityPower_one,inv_one,conjugate_one]⟩
  refine ⟨grade X,Cut.graded_local _ _ hx,fun A h ↦ ?_⟩
  rw [parityPower_odd,inv_eq_of_mul_eq_one_right (regionParity_square _),
    regionParity_conjugate (localAlg_mono (Finset.sup_mono h) hx)]

namespace Family
variable {G B : Type} [Group G] [Group B] {e : Extension G B} (f : Family G)
  (s : Section e) (L : ℕ)

theorem truncated_nested (h : A ⊆ T) (g : B) :
    cutoff A (f.truncated s L T g) = f.truncated s L A g := by
  unfold truncated
  split
  · rfl
  · exact cutoff_nested h _

def defectCircuit (A : Finset Site) (g h : B) :=
  f.truncated s L A g ++ f.truncated s L A h ++ adjCircuit (f.truncated s L A (g*h))

theorem defect_nested (h : A ⊆ T) (g k : B) :
    cutoff A (f.defectCircuit s L T g k) = f.defectCircuit s L A g k := by
  simp only [defectCircuit,cutoff_append,cutoff_adj,truncated_nested _ _ _ h]

theorem theta_value (A : Finset Site) (g k : B) :
    f.theta s L A g k = value (f.defectCircuit s L A g k) *
      (parityPower (regionParity (A.sup f.cell.net)) (omega s g k))⁻¹ := by
  simp only [defectCircuit,value_append,adjCircuit_value,theta,defect,mul_inv_rev,mul_assoc]

variable {f s L}
  (v : ∀ g, ValidCircuit f.cell.net A 0 m (f.truncated s L A g))

include v

theorem defect_valid (g h : B) :
    ValidCircuit f.cell.net A 0 (3*m) (f.defectCircuit s L A g h) := by
  rw [show 3*m = m+m+m by omega]
  exact ((v g).chain (v h)).chain (v _).adj

theorem theta_range (g h : B) :
    Bidirectional f.cell.net A (3*(m*m)) (f.theta s L A g h) := by
  have t := f.cell.geometric
  have x (a : B) := (diskQCA_of_circuit t (v a)).both
  have p := Bidirectional.parity t A (omega s g h)
  rw [show 3*(m*m) = m*m + m*m + (0+m*m) by omega]
  exact ((x g).mul (x h) t).mul (p.mul (x (g*h)) t).inv t

end Family
end Onsiteability
