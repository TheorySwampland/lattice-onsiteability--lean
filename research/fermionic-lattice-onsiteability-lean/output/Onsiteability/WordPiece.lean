import Onsiteability.GroupPiece

/-! # An explicit component of the signed edge word at each physical block -/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density.Texture

open scoped Classical in
theorem outside_le {ι : Type} [Fintype ι] (K : ι → Region) {i j : ι} (e : j ≠ i) :
    K j ≤ Piece.outside K Finset.univ i :=
  Finset.le_sup (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {K : T → Region} {f : T → Address}

def fragment (x y : T) (f : T → Address) (a : Edges T) (i : T) :=
  parityPower (majorana (f i)) (Multiplicative.ofAdd (incidence x y a i))

theorem unit_piece (d : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (m : ∀ i, f i ∈ (K i).1)
    (x y : T) (a : Edges T) (i : T) :
    Piece (K i) (Piece.outside K Finset.univ i) (unit x y f a) (fragment x y f a i)
      (Multiplicative.ofAdd (incidence x y a i)) := by
  let S := Piece.outside K Finset.univ i
  let c := majorana (f i)
  let P := fun u ↦ ∃ b, Piece (K i) S u (parityPower c b) b
  have s : Disjoint (K i) S :=
    Piece.disjoint (fun i _ j _ ↦ d i j) (Finset.mem_univ i)
  have one : P 1 := ⟨1,by rw [parityPower_one]; exact Piece.one _ _⟩
  have mul (u v) (h : P u) (k : P v) : P (u*v) := by
    obtain ⟨b,h⟩ := h
    obtain ⟨l,k⟩ := k
    refine ⟨b*l,?_⟩
    rw [← OddEndpoint.power_add (show c*c = 1 from majorana_self _) b l]
    exact h.mul k s
  have sg' (j) : P (sg j) := by
    refine ⟨1,?_⟩
    rw [parityPower_one]
    exact Piece.away _ (phase_local _ _).1
  have single (j) : P (majorana (f j)) := by
    by_cases e : j = i
    · subst j
      refine ⟨odd,?_⟩
      rw [parityPower_odd]
      exact Piece.here (LocalDegree.odd_unit (majorana_mem (m i)) (majorana_odd _)) _
    refine ⟨1,?_⟩
    rw [parityPower_one]
    have t : K j ≤ S := outside_le K e
    exact Piece.away _ (localAlg_mono t (majorana_mem (m j)))
  have w : P (unit x y f a) := product_invariant (form x y) (gate x y f) a P one mul sg'
    (fun j ↦ mul _ _ (single j.2) (single _))
  obtain ⟨b,h⟩ := w
  obtain rfl := (h.degree s).unique (unit_degree d m x y a i)
  exact h

end Onsiteability.Texture
