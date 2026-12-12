import Onsiteability.RoundProgram

/-! # A full measured cap may include arbitrary spectator registers around the selected blocks -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {R S : Region}
  {p : Resolution R I} {K : J → Region} {u v w : U} {F H : I → U} {a b : I → J → F₂}
open Plaquette
variable {D : Region} {T : Finset J} {w₀ : J → F₂}

theorem BlockAction.on_cap (h : BlockAction K u w₀)
    (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (sub : T.sup K ≤ S) (off : ∀ i, i ∉ T → Disjoint S (K i)) :
    EndDegree S u (Multiplicative.ofAdd (∑ i ∈ T, w₀ i)) := by
  have e : EndDegree (T.sup K) u (Multiplicative.ofAdd (∑ i ∈ T, w₀ i)) := by
    clear sub off
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty,Finset.sum_empty]
      exact EndDegree.separate disjoint_bot_left h.localEven.1
    | @insert i T hi ih =>
      have s : Disjoint (K i) (T.sup K) := Finset.disjoint_sup_right.mpr
        fun j hj ↦ d i j (fun a ↦ hi (a.symm ▸ hj))
      rw [Finset.sup_insert,Finset.sum_insert hi]
      exact (h.degree i).join ih s
  have l : CircleNet.rest S (T.sup K) ≤ S := ⟨Finset.sdiff_subset,Finset.sdiff_subset⟩
  have f : Disjoint (CircleNet.rest S (T.sup K)) (Finset.univ.sup K) := by
    refine Finset.disjoint_sup_right.mpr fun i _ ↦ ?_
    by_cases a : i ∈ T
    · exact (CircleNet.rest_disjoint S _).symm.mono_right (Finset.le_sup a)
    exact (off i a).mono_left l
  have q := e.join (EndDegree.separate f h.localEven.1) (CircleNet.rest_disjoint S _)
  have eq := CircleNet.split_rest S (T.sup K)
  rw [inf_eq_right.mpr sub] at eq
  rwa [eq,mul_one] at q

theorem Profile.cap (h : Profile p K u a)
    (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (sub : T.sup K ≤ S) (off : ∀ i, i ∉ T → Disjoint S (K i))
    (q : ∀ x, conjugate (regionParity S) (p.P x) = p.P x) (x : I) :
    ColumnGrade S (p.P x) u (∑ i ∈ T, a x i) := by
  obtain ⟨F,v⟩ := h
  have e := (v.physical x).on_cap d sub off
  have y := (v.column x).turn (q x)
  rw [e] at y
  exact y.trans (Eq.symm ((v.column x).left _))

end Onsiteability
