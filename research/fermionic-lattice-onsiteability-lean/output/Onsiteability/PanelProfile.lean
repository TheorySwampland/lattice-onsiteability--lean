import Onsiteability.PanelProgram

/-! # Physical block degree and identical local cutoffs of masked pair schedules -/

noncomputable section
namespace Onsiteability.PairPanel
open SignWord Density.Texture Face
open scoped Classical

variable {I T : Type} [Fintype I] [AddCommGroup T] [DecidableEq T] [Fintype T]
  {R : Region} {P : Resolution R I} {K : T → Region} {n : Site → Region}
  {L r : ℕ} {x y : T} {f : T → Address} (b : PairPanel P K n L r x y f)
  {a c : I → Texture.Edges T} {A : Finset Site}

theorem profile (a : I → Texture.Edges T) :
    Profile P K (value (b.program a)) (fun i ↦ Texture.incidence x y (a i)) := by
  let l := scheduleOrder (Face.colors r) b.index
  let q := Texture.gate x y f
  refine ⟨fun i ↦ (l.map (physical q (a i))).prod,b.split,fun i ↦ ?_,fun i ↦ ?_⟩
  · have perm : l.Perm Finset.univ.toList := order_perm _ _ (fun _ ↦ key_mem ..)
    exact BlockAction.physical_word b.disjoint b.mode b.separate b.px b.py (a i) perm
  rw [program,schedule_value]
  refine prod_column (v := fun t ↦ (b.gate a t).op) (w := physical q (a i)) l
    (fun j ↦ ?_) (fun j ↦ Resolution.binary_right (b.commutes j) (fun i ↦ a i j) i)
  exact Resolution.powered (b.commutes j) a i i

theorem list_cut (l : List (Texture.Edge T))
    (e : ∀ i, b.supp i ⊆ A → ∀ j, a j i = c j i) :
    ((l.map (b.gate a)).filter (fun g ↦ decide (g.support ⊆ A))) =
      ((l.map (b.gate c)).filter (fun g ↦ decide (g.support ⊆ A))) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.filter_cons,List.filter_cons,ih]
    by_cases m : b.supp i ⊆ A
    · rw [b.gate_eq i (e i m)]
    simp [gate,m]

theorem cut_eq (e : ∀ i, b.supp i ⊆ A → ∀ j, a j i = c j i) :
    cutoff A (b.program a) = cutoff A (b.program c) := by
  simp only [cutoff,program,schedule,List.map_map]
  exact List.map_congr_left fun _ _ ↦ b.list_cut _ e

theorem agrees (ha : b.Reads a) (hc : b.Reads c) (sep : Separated n)
    {D : ℕ → Finset Site} (t : ∀ k ≤ layers r, D k ⊆ A)
    (z : ∀ k < layers r, D k ⊆ D (k+1) ∧ Surrounds L (layers r) (torus L) (D k) (D (k+1)))
    (e : ∀ i, b.supp i ⊆ A → ∀ j, a j i = c j i) :
    Cut.AgreesOn (value (b.program a)) (value (b.program c)) ((D 0).sup n) := by
  intro X hX
  have cone (l : ℕ) (hl : l ≤ layers r) : LightCone L (layers r) (torus L) A l D :=
    ⟨fun k m ↦ t _ (m.trans hl),fun k m ↦ z _ (m.trans_le hl)⟩
  rw [(circuit_lightCone sep (b.valid ha).2 (cone _ (b.valid ha).1) hX).2,
    (circuit_lightCone sep (b.valid hc).2 (cone _ (b.valid hc).1) hX).2,b.cut_eq e]

end Onsiteability.PairPanel
