import Onsiteability.Subcircle
import Onsiteability.PhysicalCut

/-!
# The literal truncation of the periodic input to a closed physical disk

The identity section value uses the empty circuit. Every other label
uses the same torus size and the given raw gate table at that size.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

namespace Family

def truncated (f : Family G) (s : Section e) (L : ℕ) (A : Finset Site) (g : B) : Circuit :=
  if g = 1 then [] else cutoff A (f.volume L (lift s g))

@[simp] theorem truncated_one (f : Family G) (s : Section e) (L : ℕ) (A : Finset Site) :
    f.truncated s L A 1 = [] := ite_eq_left rfl

def plain (f : Family G) (s : Section e) (L : ℕ) (D : Disk) : Restriction B :=
  ⟨plainCut D,fun g ↦ value (f.truncated s L (D.sites 0) g),fun _ _ ↦ []⟩

/-- This uses only physical parity. There is no boundary implementation
claim for the empty table in the auxiliary restriction. -/
def theta (f : Family G) (s : Section e) (L : ℕ) (A : Finset Site) :=
  defect s (regionParity (A.sup f.cell.net)) (fun g ↦ value (f.truncated s L A g))

theorem plain_defect (f : Family G) (s : Section e) (L : ℕ) (D : Disk) (r : ℕ) :
    (f.plain s L D).omegaBoundary D r f s = f.theta s L (D.sites 0) := by
  funext g k
  rw [Restriction.omegaBoundary,Cut.P,plain]
  simp only [D.plain_net]
  rfl

@[simp] theorem theta_one (f : Family G) (s : Section e) (L : ℕ) (A : Finset Site) (g : B) :
    f.theta s L A 1 g = 1 := by simp [theta,defect,value]

end Family

variable [Finite B] {f : Family G}

theorem Admissible.plain_reference (h : Admissible e f) (s : Section e) :
    ∃ k : ℕ, ∀ D : Disk, ∃ N : ℕ, ∀ L, Compatible f.cell.q N L →
      FitsDisk D L k ∧
      (∀ g, ValidCircuit f.cell.net (D.sites 0) 0 (margin k) (f.truncated s L (D.sites 0) g)) ∧
      (f.plain s L D).Agrees D (margin k) f s := by
  classical
  let _ := Fintype.ofFinite B
  have patch := h.patch
  obtain ⟨n,k,h⟩ := h
  refine ⟨k,fun D ↦ ?_⟩
  obtain ⟨u,hu⟩ := FitsDisk.large D k
  obtain ⟨z,hz⟩ := within_box (D.core (margin k))
  choose N m hp using fun g ↦ patch (lift s g) z
  refine ⟨max (max n u) (Finset.univ.sup N),fun L hL ↦ ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hL.2.1
  obtain ⟨a₁,a₂⟩ := max_le_iff.mp a
  have fit := hu L a₂
  have law := h L ⟨hL.1,a₁,hL.2.2⟩
  have vc (g : B) : ValidCircuit f.cell.net (D.sites 0) 0 (margin k)
      (f.truncated s L (D.sites 0) g) := by
    rw [Family.truncated]
    split
    · exact ⟨Nat.zero_le _,by simp⟩
    · exact cutoff_plane_valid fit (Finset.Subset.refl _) (law.1 _).2
  refine ⟨fit,vc,D.plain_valid _,fun g ↦ ⟨?_,fun X hx ↦ ?_⟩⟩
  · change DiskQCA ((plainCut D).net D _ f.cell) _ _ _
    rw [D.plain_net]
    exact diskQCA_of_circuit (fun i ↦ (f.cell.device i).located i 0) (vc g)
  · change PlaneValue f _ X (conjugate (value (f.truncated s L (D.sites 0) g)) X)
    by_cases e : g = 1
    · subst g
      rw [lift_one,Family.truncated_one,show value [] = 1 from rfl,conjugate_one]
      exact ⟨n,fun t ht ↦ by rw [(h t ht).2.2.1,conjugate_one]⟩
    · rw [Family.truncated,ite_eq_right e,← cutoff_on_disk f.cell.separated fit
        (show D.sites (-(2*k:ℝ)) ⊆ D.sites 0 from D.mono (by simp)) (law.1 _).2 hx]
      have l : N g ≤ L := (Finset.le_sup (f := N) (Finset.mem_univ g)).trans b
      exact (hp g L ⟨hL.1,l,hL.2.2⟩ X (localAlg_mono (Finset.sup_mono hz) hx)).2

end Onsiteability
