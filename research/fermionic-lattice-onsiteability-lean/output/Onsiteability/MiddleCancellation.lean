import Onsiteability.EdgeResidue

/-!
# Exact cancellation on every straight middle including the extra odd modes

Only conjugations are compared. No phase of a chosen edge implementer
is needed, and the inverse reference sends the same patch into itself.
-/

noncomputable section
namespace Onsiteability

theorem Cut.AgreesOn.cancel_edge {R : Region} {d w u v x y : U}
    (law : AgreesOn (d * act w v) u R) (out : AgreesOn x u R)
    (inp : AgreesOn y v R) (stationary : Carries w⁻¹ R R) :
    ∀ X ∈ localAlg R, conjugate (x⁻¹ * d * act w y) X = X := by
  intro X hx
  have a := law X hx
  rw [conjugate_mul,conjugate_act] at a
  rw [conjugate_mul,conjugate_mul,conjugate_act,inp _ (stationary X hx),a,← out X hx,
    ← conjugate_mul,inv_mul_cancel,conjugate_one]

namespace Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}

omit [Group B] in
theorem pad_agree {c : Cell} {I K : Finset Site} {a d : U}
    (u : LocalEven (I.sup (enlarged c D)) a) (v : LocalEven (I.sup (enlarged c D)) d)
    (h : Cut.AgreesOn a d (K.sup (enlarged c D))) :
    Cut.AgreesOn a d (K.sup (balanced c D B)) := by
  rw [balanced,Finset.sup_sup]
  have p := Prod.disjoint_iff.mp (fresh_regions c D B I K)
  exact h.sup fun _ hm ↦ (u.fixes p hm).trans (v.fixes p hm).symm

namespace GridEquations
variable (eq : GridEquations s f n D j r k m Y v R A T P)
  (pad : CommonPad e f.cell D (2*n*N) m q A T Q A' T')
  (H : OpenGates s f.cell D n b (radius r j m) A T Y P E)
  (pn : 0 < n) (p : 0 < N) (room : edgeMargin b (radius r j m) ≤ n)
include eq pad

theorem middle_law (d : Side) (i : Grid N) {a : ℕ} (ha : m+j ≤ a) (hw : b+(m+j) ≤ 2*n)
    (g : B) (z : Grid N → B) :
    let F := edge s A T Y P i (d.next i)
    Cut.AgreesOn
      (initial s A T Y P g z * act (T' (lift s g)) (F (g⁻¹*z i) (g⁻¹*z (d.next i))))
      (F (z i) (z (d.next i))) ((d.middle n b a i).sup (balanced f.cell D B)) := by
  obtain ⟨_,_,_,_,t,_,_,_,_,_,_,_,_,u,w⟩ := eq
  let F := edge s A T Y P i (d.next i)
  have l (x y) : LocalEven ((torus (2*n*N)).sup (enlarged f.cell D)) (F x y) :=
    (u x _).2.localEven
  let q := g⁻¹ • z
  change Cut.AgreesOn (initial s A T Y P g z * act (T' (lift s g)) (F (q i) (q (d.next i)))) _ _
  rw [pad.reference_act _ (l _ _)]
  have e := t.1 (lift s g)
  refine pad_agree ((u g z).2.localEven.mul ((e.mul (l _ _)).mul e.inv)) (l _ _) ?_
  exact fun _ hx ↦ w d i b hw g z _ (localAlg_mono (Finset.sup_mono (Side.middle_mono ha)) hx)

include H pn p

theorem middle_cancel (size : edgeLoss b (radius r j m) ≤ n)
    (g : B) (z : Grid N → B) (d : Side) (i : Grid N) :
    ∀ X ∈ localAlg ((d.middle n b (edgeLoss b (radius r j m)) i).sup (balanced f.cell D B)),
      conjugate (reduced s A' T' Y P E g z) X = X := by
  have rm := (margin_le_loss ..).trans size
  have ha : m+j ≤ edgeLoss b (radius r j m) := by
    unfold edgeLoss edgeMargin radius
    omega
  have hw : b+(m+j) ≤ 2*n := by unfold edgeMargin radius at rm; omega
  rw [eq.after_edge pad]
  refine (eq.middle_law pad d i ha hw g z).cancel_edge (H.at_middle pn rm z d i)
    (H.at_middle pn rm (g⁻¹ • z) d i) ?_
  exact Carries.aggregate fun x hx ↦ (pad.stationary _).inv.zero_at (Finset.Subset.refl _)
    (Side.middle_sub pn p i d _ _ hx)

end GridEquations
end Face
end Onsiteability
