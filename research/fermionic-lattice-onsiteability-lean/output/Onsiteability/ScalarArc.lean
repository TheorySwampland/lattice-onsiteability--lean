import Onsiteability.ScalarFlux

/-! # Scalar defect on the rim and the two endpoint phases of a selected arc -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L] {d : ℕ}
variable {u : G → Density.Rule L A} {a b : G → G → Density.Rule L A}
  {c : G → G → G → Density.Rule L A} {M : Finset Point} {l : ℤ} {n : ℕ}

def faceSum (M : Finset Point) (d : ℕ) (x : Config L) (u : Density.Rule L A) :=
  ∑ v ∈ M, sample d x u v

def arcSum (M : Finset Point) (I : Mask) (d : ℕ) (x : Config L) (a b : Density.Rule L A) :=
  flux M I (sample d x a,sample d x b)

theorem face_boundary (M : Finset Point) (d : ℕ) (x : Config L) (a b : Density.Rule L A) :
    faceSum M d x (Density.div (move ex ^ d) (move ey ^ d) a b) =
      arcSum M (fun _ ↦ true) d x a b := by
  rw [faceSum,Density.div,map_add,sample_diff,sample_diff]
  change _ = ∑ v ∈ M, boundary _ _ v
  simp [boundary,diff,clip,keep,sub_eq_add_neg]

theorem defect_phase (h : Density.BlockLift d u a b c)
    (M : Finset Point) (x : Config L) (g k : G) :
    let t := fun i ↦ square (move ex) (move ey) d (u i)
    faceSum M d x (t k) - faceSum M d x (t (g*k)) + faceSum M d (k • x) (t g) =
      arcSum M (fun _ ↦ true) d x (a g k) (b g k) := by
  rw [← face_boundary,← h.1]
  simp only [faceSum,d₁,map_add,map_sub,sample_pull,Pi.add_apply,Pi.sub_apply,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem scalar_curl (h : Density.BlockLift d u a b c) (x : Config L) (g j k : G) :
    sample d x (d₂ pull a g j k) = diff ey (sample d x (c g j k)) ∧
    sample d x (d₂ pull b g j k) = -diff ex (sample d x (c g j k)) := by
  obtain ⟨r,t⟩ := h.2 g j k
  rw [eq_neg_of_add_eq_zero_left r,sub_eq_zero.mp t,map_neg,sample_diff,sample_diff,neg_neg]
  exact ⟨rfl,rfl⟩

theorem arc_phase (h : Density.BlockLift d u a b c) (q : Spans M l n)
    (x : Config L) (g j k : G) :
    arcSum M rightHalf d x (a j k) (b j k) - arcSum M rightHalf d x (a (g*j) k) (b (g*j) k) +
      arcSum M rightHalf d x (a g (j*k)) (b g (j*k)) -
      arcSum M rightHalf d (k • x) (a g j) (b g j) =
        sample d x (c g j k) (pole l) - sample d x (c g j k) (pole (l+n)) := by
  rw [← flux_curl q,← (scalar_curl h x g j k).1,← (scalar_curl h x g j k).2]
  simp only [arcSum,d₂,map_sub,map_add,sample_pull]
  rw [← map_sub,← map_add,← map_sub]
  rfl

end Onsiteability.Plaquette
