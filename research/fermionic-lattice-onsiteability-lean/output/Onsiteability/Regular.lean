import Onsiteability.Column
import Onsiteability.Transport
import Onsiteability.Support

/-!
# A graded reference action obtained from a bosonic quotient register

For a finite region R add one ordinary |B|-dimensional label. On label b let g
act on R by its full parity raised to the multiplier in g s(b) = p^t s(π(g)b),
then move the label to π(g)b. This works on *any* finite region. The empty R
gives the ordinary quotient regular representation. A single complex mode gives
the graded regular representation of the manuscript. Centrality replaces any
choice of splitting. The invariant reference projection is handled separately.
-/

noncomputable section
namespace Onsiteability

@[simp] theorem modeParity_square (x : Address) : modeParity x * modeParity x = 1 := by
  apply Subtype.ext
  have hs : star (modeParity x).val = (modeParity x).val := by
    change star (1 - occupied x - occupied x) = 1 - occupied x - occupied x
    rw [star_sub, star_sub, star_one, occupied, star_mul, star_star]
  have h := (modeParity x).property.1
  rw [hs] at h
  exact h

@[simp] theorem regionParity_square (R : Region) : regionParity R * regionParity R = 1 := by
  suffices ∀ l : List Address, (l.map modeParity).prod * (l.map modeParity).prod = 1 from
    this R.1.toList
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : Commute (modeParity x) (l.map modeParity).prod :=
      Commute.list_prod_right _ _ (fun u hu ↦ by
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
        exact modeParity_commute _ _)
    rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (l.map modeParity).prod,
      hx.symm.eq, mul_assoc, ih, mul_one, modeParity_square]

/-- A local action of the parity kernel, including when R is purely bosonic. -/
def kernelRep (R : Region) : Bit →* U where
  toFun := parityPower (regionParity R)
  map_one' := parityPower_one _
  map_mul' a b := by
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp

theorem kernelRep_local (R : Region) (t : Bit) : LocalEven R (kernelRep R t) := by
  rcases bit_cases t with rfl | rfl
  · rw [map_one]
    exact LocalEven.one R
  · exact regionParity_local R

variable {G B : Type} [Group G] [Group B] [Fintype B] [DecidableEq B]
  {e : Extension G B} (s : Section e) (he : Central e)
  {R : Region} (m : MatrixFactor (localAlg R) B)

/-- Operator on a specified commuting matrix factor of quotient labels. -/
def regularUnit (g : G) : U :=
  m.controlled (Equiv.mulLeft (e.rightHom g)) (fun b ↦ kernelRep R (multiplier s g b))
    (fun _ ↦ (kernelRep_local _ _).1)

theorem regularUnit_val (g : G) :
    (regularUnit s m g).val = m.column (fun b ↦ e.rightHom g * b)
      (fun b ↦ kernelRep R (multiplier s g b)) := rfl

/-- Genuine graded action with no phase ambiguity. -/
def regularRep (he : Central e) : G →* U where
  toFun := regularUnit s m
  map_one' := by
    apply Subtype.ext
    rw [regularUnit_val]
    simpa using m.column_id 1
  map_mul' g h := by
    apply Subtype.ext
    change (regularUnit s m (g*h)).val = (regularUnit s m g).val * (regularUnit s m h).val
    rw [regularUnit_val, regularUnit_val, regularUnit_val,
      m.column_mul _ _ _ _ (fun _ ↦ (kernelRep_local _ _).1)]
    simp [multiplier_mul s he, Function.comp_def, mul_assoc]

theorem regularRep_val (g : G) :
    (regularRep s m he g).val = m.column (fun b ↦ e.rightHom g * b)
      (fun b ↦ kernelRep R (multiplier s g b)) := rfl

theorem regularRep_parity : regularRep s m he (parity e) = regionParity R := by
  apply Subtype.ext
  rw [regularRep_val]
  have ht : e.rightHom (parity e) = 1 := e.rightHom_inl _
  simpa [ht, show kernelRep R odd = regionParity R from rfl] using m.column_id (regionParity R)

/-- Re-index the spin factor by the actual group elements. -/
def labelFactor {x : Address} (hx : x ∉ R.2) (σ : B ≃ Fin (level x + 1)) :
    MatrixFactor (localAlg R) B where
  E i j := spin x (σ i) (σ j)
  mul i j k l := by
    change (bosonFactor hx).E (σ i) (σ j) * (bosonFactor hx).E (σ k) (σ l) = _
    rw [MatrixFactor.mul]
    simp only [σ.injective.eq_iff]
    rfl
  adj _ _ := star_spin _ _ _
  total := (σ.sum_comp (fun i ↦ spin x i i)).trans (bosonFactor hx).total
  comm i j := (bosonFactor hx).comm (σ i) (σ j)

variable {x : Address} (hx : x ∉ R.2) (σ : B ≃ Fin (level x + 1))

theorem regularRep_onsite :
    Onsite e (R ⊔ (∅, {x})) (regularRep s (labelFactor hx σ) he) := by
  refine ⟨fun g ↦ ?_, (regularRep_parity s he _).trans ?_⟩
  rotate_left
  · simp [regionParity]
  constructor
  · rw [regularRep_val]
    exact (labelFactor hx σ).column_mem (T := localAlg (R ⊔ (∅,{x})))
      (fun i j ↦ spin_mem (x := x) (by simp) (σ i) (σ j))
      (fun b ↦ e.rightHom g * b) (fun b ↦ kernelRep R (multiplier s g b))
      (fun b ↦ ((kernelRep_local R (multiplier s g b)).mono le_sup_left).1)
  · rw [regularRep_val]
    have heven (i j : B) : IsEven ((labelFactor hx σ).E i j) :=
      grade_spin x (σ i) (σ j)
    exact (labelFactor hx σ).column_even heven
      (fun b ↦ e.rightHom g * b) (fun b ↦ kernelRep R (multiplier s g b))
      (fun b ↦ (kernelRep_local R (multiplier s g b)).2)

/-- Exact action on a column of the classical control algebra. -/
theorem regularRep_entry (g : G) (i j : B) {X : Op} (hX : X ∈ localAlg R) :
    (regularRep s m he g).val * (X * m.E i j) =
      (kernelRep R (multiplier s g i)).val * X * m.E (e.rightHom g*i) j :=
  m.column_entry _ _ _ _ hX

end Onsiteability
