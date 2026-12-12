import Onsiteability.Definition
import Onsiteability.Grading
import Onsiteability.Product

/-!
# The distinct late-stabilization reading of the disk test

See the local Atlas review in input/patch/wall.md. The main theorem uses the
collar factors already at disk level. Here one can use ordinary bosonic padding
at that level but all new fermions are withheld until the old defect has been
computed. This is a second predicate. No necessity theorem for it is inferred.
-/

noncomputable section
namespace Onsiteability.Late

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

/-- The disk is allowed the full original region and any bosonic padding.
New fermionic registers can only be used by the subsequent representatives. -/
def initial (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : Site) : Region :=
  ((c.net x).1,(d.net D r c x).2)

/-- Select a disk lift before adjoining new fermions. -/
def Agrees (a : Restriction B) (D : Disk) (r : ℕ) (F : Family G) (s : Section e) : Prop :=
  a.cut.Valid D r ∧ ∀ g,
    DiskQCA (initial a.cut D r F.cell) a.cut.inside r (a.disk g) ∧
    ∀ X ∈ localAlg ((D.core r).sup F.cell.net),
      PlaneValue F (lift s g) X (conjugate (a.disk g) X)

/-- Compute the defect with the original grading. Bosonic padding has no parity. -/
def omegaBoundary (a : Restriction B) (c : Cell) (s : Section e) (g h : B) : U :=
  defect s (regionParity (a.cut.inside.sup c.net)) a.disk g h

/-- The ordinary matrix amplification now acts only on the full-index test
and actual circuit representative. The old defect acts trivially there. -/
def BoundaryValid (a : Restriction B) (D : Disk) (r : ℕ) (F : Family G) (s : Section e) : Prop :=
  ∀ g h, a.cut.IndexOne D r F.cell (omegaBoundary a F.cell s g h) ∧
    ValidCircuit (a.cut.net D r F.cell) (a.cut.belt D r : Set Site) 0 r (a.boundary g h) ∧
    value (a.boundary g h) = omegaBoundary a F.cell s g h

/-- The same successive interval choices are required after this alternative
first step. No index, interval operator or endpoint phase is supplied freely. -/
def Vanishing (s : Section e) (F : Family G) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
    Agrees a D r F s ∧ BoundaryValid a D r F s ∧
    ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Valid a D r I F.cell

/-- Alternative equivalence. Its right-hand side still allows honest graded ancillas. -/
def Claim : Prop :=
  ∀ (G B : Type) [Group G] [Group B] [Finite G] [Finite B]
    (e : Extension G B) (_ : Central e) (s : Section e) (F : Family G),
      Admissible e F → (Vanishing s F ↔ StablyOnsite e F)

/-- Plain extension by identity with a newly counted parity Q changes the
actual defect. The change is on the right of the old defect. -/
theorem defect_identity_extension {A : Type} [Group A] (s : Section e)
    {P Q : A} (hc : Commute P Q) (u : B → A) (g h : B) :
    defect s (P*Q) u g h = defect s P u g h * (parityPower Q (omega s g h))⁻¹ := by
  rw [defect, defect]
  rcases bit_cases (omega s g h) with ht | ht
  · simp [ht]
  · rw [ht, parityPower_odd, parityPower_odd, parityPower_odd, hc.eq]
    group

/-- A single extra complex mode really changes the grading operator. -/
theorem single_parity_ne_one (x : Address) : modeParity x ≠ 1 := by
  intro h
  have he := modeParity_create_self x
  rw [h, conjugate_one] at he
  have hz : (2 : ℂ) • create x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
  have h0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hn := create_star_anticomm x x
  let _ := hilbert_nontrivial
  simp [h0] at hn

theorem extra_mode_changes_defect (s : Section e) (R : Region) {x : Address}
    (hx : x ∉ R.1) (u : B → U) {g h : B} (hw : omega s g h = odd) :
    defect s (regionParity (R ⊔ ({x},∅))) u g h ≠ defect s (regionParity R) u g h := by
  have hd : Disjoint R ({x},∅) := by simp [Prod.disjoint_iff,hx]
  have hc := (regionParity_local R).commute (regionParity_local ({x},∅)) (Prod.disjoint_iff.mp hd)
  rw [regionParity_sup hd, defect_identity_extension s hc, hw, parityPower_odd,
    show regionParity ({x},∅) = modeParity x by simp [regionParity]]
  simpa using single_parity_ne_one x

end Onsiteability.Late
