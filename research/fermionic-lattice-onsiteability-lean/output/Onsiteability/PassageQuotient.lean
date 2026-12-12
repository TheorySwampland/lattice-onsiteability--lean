import Onsiteability.PassageDeepAction

/-! # Compare the transported interval and the actual target on all deep inputs -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {p : Passage} {j : ℕ} {X : Op}

theorem direct_truncated {C : Circuit} (vc : ValidCircuit p.n (p.d.belt p.D p.r) 0 p.r C)
    (hj : j+1 ≤ 10) (hx : X ∈ localAlg (p.inside j)) :
    conjugate (p.truncated C) X = conjugate (value C) X := by
  have h := inverse_truncated vc.adj hj hx
  rw [truncated,cutoff_adj,adjCircuit_value,adjCircuit_value,inv_inv,inv_inv] at h
  exact h

namespace Bridge
section
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {a b : Restriction B} {i t : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Input s f a i) (y : p.Input s f b t)
include h x y

theorem full_defect_input (g k : B) :
    b.omegaBoundary p.D p.r f s g k =
      lifted a.disk (a.omegaBoundary p.D p.r f s) (fun z ↦ value (C z)) g k := by
  have t : ∀ z, Commute (a.cut.P p.D p.r f.cell) (value (C z)) := by
    intro z
    rw [x.cut,x.cell]
    exact (show Bidirectional p.n p.d.inside _ _ from circuit_motion (h.circuit z)).localEven.commutes_parity
  have r : b.cut = a.cut := y.cut.trans x.cut.symm
  have e : b.disk = fun z ↦ value (C z) * a.disk z := funext h.change
  rw [Restriction.omegaBoundary,r,e,defect_change s _ a.disk _ t]
  rfl

theorem inverse_change_input (g k : B) (hx : X ∈ localAlg (p.inside 0)) :
    conjugate (lifted a.disk (p.op a i) (p.part C) g k)⁻¹ X =
      conjugate (p.op b t g k)⁻¹ X := by
  have bg := circuit_motion (h.circuit g)
  have bk := circuit_motion (h.circuit k)
  have d := x.disk g
  have x₁ := bg.inv.deep (by decide) (by decide) hx
  have x₂ := d.inv.deep (by decide) (by decide) x₁
  have x₃ := bk.inv.deep (by decide) (by decide) x₂
  have x₄ := d.deep (by decide) (by decide) x₃
  obtain ⟨_,v,e⟩ := x.boundary g k
  rw [x.cut,x.cell] at v
  have q : p.Motion 1 (a.omegaBoundary p.D p.r f s g k) := by rw [← e]; exact circuit_motion v
  have x₅ := q.inv.deep (by decide) (by decide) x₄
  rw [y.inverse_op g k (by decide) hx,h.full_defect_input x y]
  simp only [lifted,prefixOp,part,act,mul_inv_rev,inv_inv,conjugate_mul]
  rw [inverse_truncated (h.circuit g) (by decide) hx,
    inverse_truncated (h.circuit k) (by decide) x₂,x.inverse_op g k (by decide) x₄,
    direct_truncated (h.circuit (g*k)) (by decide) x₅]

theorem difference_support_input {u v : B → U} (div : ∀ g, p.Division (p.part C g) (u g) (v g))
    (g k : B) :
    LocalEven (p.region 30 p.a p.a ⊔ p.region 30 p.b p.b)
      (p.op b t g k * (lifted a.disk (p.op a i) (p.part C) g k)⁻¹) := by
  have loc := ((y.on_arc g k).raise (by decide : 1 ≤ 12)).mul (x.new_local div g k).inv
  apply LocalEven.trim loc (S := p.inside 0)
  · unfold region inside
    rw [← Finset.sup_union,← Finset.sup_union]
    exact Finset.sup_mono p.covered
  · intro X hx
    rw [conjugate_mul,h.inverse_change_input x y g k hx,← conjugate_mul,mul_inv_cancel,conjugate_one]

end

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {a b : Restriction B} {i t : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Reading s f a i) (y : p.Reading s f b t)
include h x y

theorem full_defect (g k : B) :
    b.omegaBoundary p.D p.r f s g k =
      lifted a.disk (a.omegaBoundary p.D p.r f s) (fun z ↦ value (C z)) g k :=
  h.full_defect_input x.input y.input g k

theorem inverse_change (g k : B) (hx : X ∈ localAlg (p.inside 0)) :
    conjugate (lifted a.disk (p.op a i) (p.part C) g k)⁻¹ X =
      conjugate (p.op b t g k)⁻¹ X :=
  h.inverse_change_input x.input y.input g k hx

theorem difference_support {u v : B → U} (div : ∀ g, p.Division (p.part C g) (u g) (v g))
    (g k : B) :
    LocalEven (p.region 30 p.a p.a ⊔ p.region 30 p.b p.b)
      (p.op b t g k * (lifted a.disk (p.op a i) (p.part C) g k)⁻¹) :=
  h.difference_support_input x.input y.input div g k

end Bridge
end Onsiteability.Passage
