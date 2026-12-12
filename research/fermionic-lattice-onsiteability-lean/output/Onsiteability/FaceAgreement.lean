import Onsiteability.FaceInterior

/-! # Equality on the entire graded interior after adding the same onsite action -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {A R T : Region} {F V : G →* U}

theorem full_agrees {d : B → U} (h : Onsite e T F) (le : R ≤ T) (sub : A ≤ R)
    (l : ∀ b, LocalEven R (d b)) (q : ∀ b, Cut.AgreesOn (d b) (F (lift s b)) A)
    (g : G) : Cut.AgreesOn (full s R d g) (F g) A := by
  let b := e.rightHom g
  let i := multiplier s g 1
  have eq : F g = kernelRep T i * F (lift s b) := by
    have z := congrArg F (decompose s g)
    rw [map_mul,← parityPower_map,h.2] at z
    exact z
  intro X hx
  have v := (l b).ad_mem (localAlg_mono sub hx)
  rw [eq,full,conjugate_mul,conjugate_mul,← q b X hx]
  change conjugate (kernelRep R i) (conjugate (d b) X) =
    conjugate (kernelRep T i) (conjugate (d b) X)
  rcases bit_cases i with z|z
  · rw [z,map_one (kernelRep R),map_one (kernelRep T)]
  rw [z]
  change conjugate (regionParity R) (conjugate (d b) X) =
    conjugate (regionParity T) (conjugate (d b) X)
  rw [regionParity_conjugate v,regionParity_conjugate (localAlg_mono le v)]

variable {L n D k m : ℕ} {f : Family G} {S : B → U}

theorem corrected_agrees (v : f.Gates s L m (square n))
    (a : Onsite e ((square n).sup (Carrier.net D)) V)
    (w : ∀ g, DiskQCA (Carrier.net D) (square n) 0 (V g))
    (l : ∀ b, LocalEven ((rim n).sup (Carrier.net D)) (S b))
    (h : Onsite e ((torus L).sup f.cell.net) F)
    (q : ∀ b, Cut.AgreesOn (value (f.truncated s L (square n) b)) (F (lift s b))
      ((inset n (k+1)).sup f.cell.net)) (b : B) :
    Cut.AgreesOn (corrected s f L (square n) V S b) (F (lift s b) * V (lift s b))
      ((inset n (k+1)).sup (f.cell.net ⊔ Carrier.net D)) := by
  let I := inset n (k+1)
  let t := Carrier.net D
  have c := Carrier.geometric D
  have sub : I ⊆ square n := inset_sub _ _
  have y : Disjoint (rim n) I :=
    (show Disjoint (frame n (k+1)) I from Finset.sdiff_disjoint).mono_left (frame_mono (by omega : 1 ≤ k+1))
  rw [Finset.sup_sup]
  apply Cut.AgreesOn.sup
  · intro X hx
    have x := (a.1 (lift s b)).fixes
      (Prod.disjoint_iff.mp (Carrier.sep D f.cell I (square n)).symm) hx
    have z := (v b).local_value.ad_mem (localAlg_mono (Finset.sup_mono sub) hx)
    rw [corrected,padLift,conjugate_mul,conjugate_mul,conjugate_mul,x,
      (l b).fixes (Prod.disjoint_iff.mp (Carrier.sep D f.cell (square n) (rim n)).symm) z]
    exact q b _ hx
  · intro X hx
    have z : conjugate (V (lift s b)) X ∈ localAlg (I.sup t) :=
      (w _).both.stationary c sub X hx
    rw [corrected,padLift,conjugate_mul,conjugate_mul,conjugate_mul,
      (v b).local_value.fixes (Prod.disjoint_iff.mp (Carrier.sep D f.cell (square n) I)) z,
      (l b).fixes (c.separated.on_sets y) z,
      (h.1 _).fixes (Prod.disjoint_iff.mp (Carrier.sep D f.cell (torus L) I)) z]

theorem square_agrees (v : f.Gates s L m (square n))
    (a : Onsite e ((square n).sup (Carrier.net D)) V)
    (w : ∀ g, DiskQCA (Carrier.net D) (square n) 0 (V g))
    {ρ : B → ℚ} {pn : 0 < n} (z : ∀ g, RimRealizes (Carrier.geometric D) pn 3 (S g) (ρ g))
    (sub : square n ⊆ torus L) (h : Onsite e ((torus L).sup f.cell.net) F)
    (q : ∀ b, Cut.AgreesOn (value (f.truncated s L (square n) b)) (F (lift s b))
      ((inset n (k+1)).sup f.cell.net)) (g : G) :
    Cut.AgreesOn (onSquare s f L n D V S g) (F g * V g)
      ((inset n (k+1)).sup (f.cell.net ⊔ Carrier.net D)) := by
  have t := onsite_pair h a (Carrier.sep D f.cell (torus L) (square n))
  have le : (square n).sup (f.cell.net ⊔ Carrier.net D) ≤
      (torus L).sup f.cell.net ⊔ (square n).sup (Carrier.net D) := by
    rw [Finset.sup_sup]
    exact sup_le_sup (Finset.sup_mono sub) le_rfl
  exact full_agrees t le (Finset.sup_mono (inset_sub _ _))
    (fun b ↦ (corrected_motion v w (rim_motion z) b).localEven)
    (corrected_agrees v a w (fun b ↦ (z b).1.localEven) h q) g

end Onsiteability.Face
