import Onsiteability.FullFaceLift
import Onsiteability.FaceConjugation

/-! # Multiplication of the actual square operators of equation (7) -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {A : Finset Site} {L n m D : ℕ} {S : B → U} {V : G →* U}

def corrected (s : Section e) (f : Family G) (L : ℕ) (A : Finset Site)
    (V : G →* U) (S : B → U) (b : B) : U :=
  S b * padLift s (fun y ↦ value (f.truncated s L A y)) V b

def onSquare (s : Section e) (f : Family G) (L n D : ℕ) (V : G →* U) (S : B → U) : G → U :=
  full s ((square n).sup (f.cell.net ⊔ Carrier.net D)) (corrected s f L (square n) V S)

def fault (X : G → U) (g h : G) := X g * X h * (X (g*h))⁻¹

theorem corrected_one (z : S 1 = 1) : corrected s f L A V S 1 = 1 := by
  simp [corrected,padLift,z,value]

theorem corrected_defect (v : f.Gates s L m A) (a : Onsite e (A.sup (Carrier.net D)) V)
    (l : ∀ b, LocalEven (A.sup (Carrier.net D)) (S b)) (g k : B) :
    defect s (regionParity (A.sup (f.cell.net ⊔ Carrier.net D))) (corrected s f L A V S) g k =
      S g * act (V (lift s g)) (S k) * f.theta s L A g k * (S (g*k))⁻¹ := by
  let T := fun b ↦ value (f.truncated s L A b)
  have ht (b) : LocalEven (A.sup f.cell.net) (T b) := (v b).local_value
  have sep := Carrier.sep D f.cell A A
  have par (b) : Commute (regionParity (A.sup f.cell.net ⊔ A.sup (Carrier.net D))) (S b) :=
    ((l b).mono le_sup_right).commutes_parity
  have c : act (padLift s T V g) (S k) = act (V (lift s g)) (S k) := by
    rw [padLift,((ht g).commute (a.1 _) (Prod.disjoint_iff.mp sep)).eq]
    exact act_ignore ((ht g).commute (l k) (Prod.disjoint_iff.mp sep)) _
  rw [Finset.sup_sup]
  unfold corrected
  rw [defect_change s _ (padLift s T V) S par,defect_pad_disjoint s sep ht a,c]
  rfl

omit [Group B] in
theorem rim_motion {ρ : B → ℚ} {pn : 0 < n}
    (z : ∀ b, RimRealizes (Carrier.geometric D) pn 3 (S b) (ρ b)) (b : B) :
    Bidirectional (Carrier.net D) (square n) 3 (S b) :=
  (z b).1.extend (Carrier.geometric D) (Carrier.geometric D)
    (fun _ ↦ le_rfl) Finset.sdiff_subset

theorem corrected_motion (v : f.Gates s L m A)
    (a : ∀ g, DiskQCA (Carrier.net D) A 0 (V g))
    (l : ∀ b, Bidirectional (Carrier.net D) A 3 (S b)) (b : B) :
    Bidirectional (f.cell.net ⊔ Carrier.net D) A (3+m*m) (corrected s f L A V S b) := by
  have t := Carrier.geometric D
  have h := f.cell.geometric.join t
  have x := (l b).extend t h (fun _ ↦ le_sup_right) (Finset.Subset.refl _)
  have y := (diskQCA_of_circuit f.cell.geometric (v b)).both.extend
    f.cell.geometric h (fun _ ↦ le_sup_left) (Finset.Subset.refl _)
  have w := (a (lift s b)).both.extend t h (fun _ ↦ le_sup_right) (Finset.Subset.refl _)
  have r := x.mul (y.mul w h) h
  rw [Nat.zero_mul,add_zero] at r
  exact r

theorem square_fault (he : Central e) (v : f.Gates s L m (square n))
    (a : Onsite e ((square n).sup (Carrier.net D)) V)
    (b : ∀ g, DiskQCA (Carrier.net D) (square n) 0 (V g))
    (l : ∀ g, Bidirectional (Carrier.net D) (square n) 3 (S g)) (g k : G) :
    let x := e.rightHom g
    let y := e.rightHom k
    fault (onSquare s f L n D V S) g k =
      S x * act (V (lift s x)) (S y) * f.theta s L (square n) x y * (S (x*y))⁻¹ := by
  have t := corrected_motion v b l
  exact (full_defect s he (fun u ↦ (t u).localEven) g k).trans
    (corrected_defect v a (fun u ↦ (l u).localEven) _ _)

end Onsiteability.Face
