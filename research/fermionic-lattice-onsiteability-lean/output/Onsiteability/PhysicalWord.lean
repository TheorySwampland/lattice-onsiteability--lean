import Onsiteability.RelativeGrade

/-! # Physical pair gates in schedule order and the exact sign left in the residual -/

noncomputable section
namespace Onsiteability

open Density.Texture SignWord
open scoped Classical

namespace SignWord
variable {ι : Type} [DecidableEq ι]

def physical (u : ι → U) (a : ι → F₂) (i : ι) := parityPower (u i) (Multiplicative.ofAdd (a i))

omit [DecidableEq ι] in
theorem physical_zero (u : ι → U) (a : ι → F₂) (i : ι) (e : a i = 0) : physical u a i = 1 := by
  rw [physical,e]
  exact parityPower_one _

theorem physical_sign (K : Form ι) (u : ι → U) (a : ι → F₂) (l : List ι) :
    ∃ z : F₂, (l.map (physical u a)).prod = sg z * (ordered K u l a).op := by
  induction l with
  | nil => exact ⟨0,by rw [sg_zero,one_mul]; rfl⟩
  | cons i l ih =>
    obtain ⟨z,t⟩ := ih
    let b := K (Pi.single i (a i)) (ordered K u l a).bits
    refine ⟨z+b,?_⟩
    rw [List.map_cons,List.prod_cons,t,sg_move,step_op,sg_add,mul_assoc,← mul_assoc (sg b),
      sg_sq,one_mul]
    rfl

end SignWord

theorem BlockAction.physical_word {T : Type} [AddCommGroup T] [DecidableEq T] [Fintype T]
    {K : T → Region} {f : T → Address} (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (m : ∀ i, f i ∈ (K i).1) (inj : Function.Injective f)
    {x y : T} (hx : x ≠ 0) (hy : y ≠ 0) (a : Texture.Edges T)
    {l : List (Texture.Edge T)} (perm : l.Perm Finset.univ.toList) :
    BlockAction K (l.map (physical (Texture.gate x y f) a)).prod (Texture.incidence x y a) := by
  obtain ⟨z,e⟩ := physical_sign (Texture.form x y) (Texture.gate x y f) a l
  rw [e,(Texture.gate_relations inj hx hy).perm perm]
  have h := (BlockAction.scalar K (sign z)).mul (BlockAction.word d m x y a)
  rw [zero_add] at h
  exact h

namespace Resolution
variable {I ι : Type} [Fintype I] {R S : Region} {p : Resolution R I}
  {f : ι → U} {a : I → ι → F₂} {i : ι}

theorem powered (h : ∀ j, Commute (f i).val (p.P j)) (a : I → ι → F₂) :
    p.preserves (fun j ↦ physical f (a j) i) := by
  intro j k
  dsimp only [physical]
  rcases bit_cases (Multiplicative.ofAdd (a j i)) with e|e
  · rw [e,parityPower_one]
    exact Commute.one_left _
  rw [e,parityPower_odd]
  exact h k

theorem power_distinguish (h : ∀ j k, a j i ≠ a k i →
    ∃ Z ∈ localAlg S, IsEven Z ∧ p.P j * Z = p.P j ∧ Z * p.P k = 0) :
    p.distinguishes (fun j ↦ physical f (a j) i) S := by
  intro j k d
  exact h j k (fun e ↦ d (by simp only [physical,e]))

end Resolution

end Onsiteability
