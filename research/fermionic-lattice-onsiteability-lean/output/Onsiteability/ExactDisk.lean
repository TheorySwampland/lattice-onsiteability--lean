import Onsiteability.Definition

/-!
# Exact restricted representations remove all four layers at once

Original manuscript, necessity-route.md, "Restriction of a circuit conjugate".
This lemma starts with honest disk restrictions; it does not assume any statement
about the index, interval, associator or phase. Extracting suitable disk restrictions
from torus witnesses is a separate problem.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

theorem valid_empty (net : Site → Region) (S : Set Site) (L r : ℕ) :
    ValidCircuit net S L r [] := ⟨Nat.zero_le _, fun _ h ↦ False.elim (List.not_mem_nil h)⟩

theorem endpoint_one (R S : Region) : EndpointPair R S 1 1 :=
  ⟨(localAlg R).one_mem, (localAlg S).one_mem, Or.inl ⟨map_one grade, map_one grade⟩⟩

/-- Use the section of an honest disk representation and empty boundary circuits. -/
def honestCut (s : Section e) (d : Cut) (V : G →* U) : Restriction B :=
  ⟨d, V ∘ lift s, fun _ _ ↦ []⟩

/-- Empty interval circuits with both endpoints equal to the identity. -/
def emptyInterval (B : Type) (r : ℕ) : IntervalChoice B where
  adjustL := fun _ _ ↦ 1
  adjustR := fun _ _ ↦ 1
  split := buffer r
  first := fun _ _ ↦ []
  last := fun _ _ ↦ []
  gammaL := fun _ _ _ ↦ 1
  gammaR := fun _ _ _ ↦ 1
  cochain := fun _ _ _ ↦ 1

theorem honest_boundary (s : Section e) (F : Family G) (D : Disk) (r : ℕ)
    (d : Cut) (V : G →* U) (hp : V (parity e) = d.P D r F.cell) :
    (honestCut s d V).BoundaryValid D r F s := by
  intro g h
  have hv : (honestCut s d V).omegaBoundary D r F s g h = 1 := by
    change defect s (d.P D r F.cell) (V ∘ lift s) g h = 1
    rw [← hp, defect_lift]
  rw [hv]
  exact ⟨fun _ ↦ indexOneAt_identity _ _ _, valid_empty _ _ _ _, rfl⟩

theorem honest_interval (s : Section e) (c : Cell) (D : Disk) (r : ℕ)
    (d : Cut) (V : G →* U) (I : Arc) (hI : D.Long r I) :
    (emptyInterval B r).Valid (honestCut s d V) D r I c := by
  let i := emptyInterval B r
  let a := honestCut s d V
  have hi : i.interval a D r I = fun _ _ ↦ 1 := by
    funext g h
    change (1 : U) * 1 * 1 = 1
    simp
  have hf : i.leftPart = fun _ _ ↦ 1 := rfl
  have hd : i.deltaL a D r I = fun _ _ _ _ ↦ 1 := by
    funext g h k l
    rw [IntervalChoice.deltaL, hf, delta_one]
  have hg : i.gammaL = fun _ _ _ ↦ 1 := rfl
  change i.Valid a D r I c
  refine ⟨⟨le_rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change buffer r + buffer r ≤ I.length
    have hbuf : 0 ≤ buffer r := by unfold buffer; positivity
    linarith [hI.1]
  · intro g h
    refine ⟨endpoint_one _ _, valid_empty _ _ _ _, valid_empty _ _ _ _, ?_⟩
    rw [hi, hf]
    exact (one_mul (1 : U)).symm
  · intro g h k
    rw [hi, gamma_one]
    exact ⟨(one_mul (1 : U)).symm, LocalEven.one _, LocalEven.one _⟩
  · intro g h k l
    rw [hd, hi, delta_one, inv_one, one_mul]
    exact ⟨LocalEven.one _, LocalEven.one _⟩
  · intro g h k l
    rw [IntervalChoice.four, hf, hg, nu_one]
    change (1 : U) = phase ((1 : Phase) * 1 * 1 * (1 * 1)⁻¹)
    simp

/-- Genuine finite restrictions with exactly the required interior and parity.
This is a sufficient input for the necessity calculation, not part of `Admissible`. -/
def HasExactDisks (e : Extension G B) (F : Family G) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ (d : Cut) (V : G →* U),
    d.Valid D r ∧ V (parity e) = d.P D r F.cell ∧
    ∀ g, Implemented (d.net D r F.cell) (d.inside : Set Site) 0 r (V g) ∧
      ∀ X ∈ localAlg ((D.core r).sup F.cell.net), PlaneValue F g X (conjugate (V g) X)

/-- All four tests for every section, every sufficiently large disk and every
sufficiently long interval, from the same family of exact restrictions. -/
theorem vanishing_of_exact_disks (s : Section e) (F : Family G)
    (h : HasExactDisks e F) : Vanishing s F := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun D hD ↦ ?_⟩
  obtain ⟨d, V, hv, hp, hlocal⟩ := h D hD
  exact ⟨honestCut s d V, ⟨hv, fun g ↦ hlocal (lift s g)⟩,
    honest_boundary s F D r d V hp, fun I hI ↦
      ⟨emptyInterval B r, honest_interval s F.cell D r d V I hI⟩⟩

end Onsiteability
