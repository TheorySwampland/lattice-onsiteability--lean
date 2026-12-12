import Onsiteability.WiderCut

/-! # The exact old disk and its newly computed boundary circuits -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {D : Disk} {a : Restriction B} {F : Family G} {r R : ℕ}

namespace RegularNet

theorem partial_reference [Finite B] (s : Section e) (he : Central e) (A : Finset Site) :
    ∃ v : Site → G →* U,
      ∀ i, Onsite e (partialNet B A i) (v i) ∧ Reference e (partialNet B A i) (v i) := by
  choose v hv hr _ using single s he 1
  refine ⟨fun i ↦ if i ∈ A then v i else 1, fun i ↦ ?_⟩
  by_cases h : i ∈ A
  · simpa only [partialNet,ite_eq_left h] using And.intro (hv i) (hr i)
  · simp only [partialNet,ite_eq_right h]
    obtain ⟨⟨hm,hn,ha,hi,hs⟩,hp⟩ := empty_even_ray
    exact ⟨⟨fun _ ↦ LocalEven.one _,(parity_bosonic (by rfl)).symm⟩,
      1,hm,hn,ha,hi,hs,hp,one_mul _,fun _ ↦ one_mul _⟩

end RegularNet

namespace Restriction

def retained (a : Restriction B) (D : Disk) (r : ℕ) (cs : B → B → Circuit) : Restriction B :=
  ⟨a.cut.retain D r,a.disk,cs⟩

variable {cs : B → B → Circuit}

theorem Agrees.retained (h : a.Agrees D r F s) (hr : r ≤ R) :
    (a.retained D r cs).Agrees D R F s := by
  refine ⟨Cut.retain_valid h.1 hr,fun g ↦ ⟨?_,fun _ hx ↦
    (h.2 g).2 _ (localAlg_mono (Finset.sup_mono (Disk.core_antitone hr)) hx)⟩⟩
  change DiskQCA ((a.cut.retain D r).net D R F.cell) a.cut.inside R (a.disk g)
  rw [Cut.retain_net _ _ _ hr]
  exact (h.2 g).1.widen hr

theorem retained_omega (hr : r ≤ R) (x y : B) :
    (a.retained D r cs).omegaBoundary D R F s x y = a.omegaBoundary D r F s x y := by
  change defect s (regionParity (a.cut.inside.sup ((a.cut.retain D r).net D R F.cell))) a.disk x y = _
  rw [Cut.retain_net _ _ _ hr]
  rfl

theorem retained_support (hi : After.Initial a D r F s) (hr : r ≤ R) (x y : B) :
    LocalEven (((a.retained D r cs).cut.belt D R).sup
      ((a.retained D r cs).cut.net D R F.cell)) ((a.retained D r cs).omegaBoundary D R F s x y) := by
  rw [retained_omega hr]
  change LocalEven ((a.cut.belt D R).sup ((a.cut.retain D r).net D R F.cell)) _
  rw [Cut.retain_net _ _ _ hr]
  exact (hi x y).1.mono (Finset.sup_mono (Cut.belt_mono hr))

end Restriction

/-- Common bound when both circuit size and honest reference dimensions
are to be accounted for. -/
def regularBound (B : Type) (r : ℕ) := max (r+6) (max (beltBound r) (2 * Nat.card B))

theorem regularBound_spec (B : Type) (r : ℕ) : r+6 ≤ regularBound B r ∧
    beltBound r ≤ regularBound B r ∧ 2 * Nat.card B ≤ regularBound B r := by
  unfold regularBound
  omega

end Onsiteability
