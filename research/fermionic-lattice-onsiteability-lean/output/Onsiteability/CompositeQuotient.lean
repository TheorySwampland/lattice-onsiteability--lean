import Onsiteability.JointAction

/-! # Two expressions for the quotient of composite left factors -/

noncomputable section
namespace Onsiteability.Pentagon

variable {A B : Type} [Group A] [Group B]

theorem factor_pair (u v x y : A) :
    (u*v)*(x*y) = (u*x)*(act x⁻¹ v*y) := by
  unfold act
  group

theorem quotient_eq {x y u v a b : A} (e : a*b = x*u*(y*v)⁻¹) (s : Commute b y) :
    (a*y)⁻¹*x = b*v*u⁻¹ := by
  have p : x = a*b*(y*v)*u⁻¹ := by rw [e,inv_mul_cancel_right,mul_inv_cancel_right]
  rw [p,mul_assoc a b,show b*(y*v) = y*b*v by rw [← mul_assoc,s.eq]]
  group

theorem quotient_right {D : B → A} {O L R : B → B → A} {a b : A}
    (p : ∀ k l, O k l = L k l * R k l) (k l m : B)
    (e : a*b = gamma D O k l m) (w : Commute b (right D L k l m)) :
    (a * right D L k l m)⁻¹ * left L k l m =
      b * (act (L k (l*m))⁻¹ (act (D k) (R l m)) * R k (l*m)) *
        (act (L (k*l) m)⁻¹ (R k l) * R (k*l) m)⁻¹ := by
  apply quotient_eq _ w
  rw [e,gamma,p k l,p (k*l) m,p l m,p k (l*m),act_mul,
    factor_pair (L k l),factor_pair (act (D k) (L l m))]
  rfl

end Onsiteability.Pentagon

namespace Onsiteability.IntervalChoice
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {c : Cell}

omit [Group B] in
theorem Factors.left_range (hf : i.Factors a D r I c) (k l : B) :
    Bidirectional (a.cut.net D r c) a.cut.inside (r*r) (i.leftPart k l) :=
  (diskQCA_of_circuit (A := a.cut.inside) (a.cut.geometric c D r)
    ((hf.2.2 k l).2.1.enlarge (Finset.coe_subset.mpr Finset.inter_subset_left))).both

theorem left_triple (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell) (k l m : B) :
    LocalEven ((patch a.cut.inside (a.cut.firstSites D r I i.split) (r*r)).sup
      (a.cut.net D r F.cell)) (right a.disk i.leftPart k l m) := by
  have p := (hf.2.2 l m).2.1.local_value
  have q := (hf.2.2 k (l*m)).2.1.local_value
  have w := (ha.2 k).1.both.transport (a.cut.geometric F.cell D r) Finset.inter_subset_left p
  exact w.mul (q.mono (Finset.sup_mono (patch_base Finset.inter_subset_left _)))

theorem quotient_located (hd : D.Large r) (hI : D.Long r I) (ha : a.Agrees D r F s)
    (hf : i.Factors a D r I F.cell) (hg : i.EvenAssociators a D r I F.cell)
    (k l m : B) :
    LocalEven ((a.cut.capSites D (jointRadius r) (I.start+i.split)).sup (a.cut.net D r F.cell))
      ((i.gammaL k l m * right a.disk i.leftPart k l m)⁻¹ * left i.leftPart k l m) := by
  let S := a.cut.firstSites D r I i.split
  let T := a.cut.lastSites D r I i.split
  let A := a.cut.inside
  let n := a.cut.net D r F.cell
  let R := fun x y ↦ value (i.last x y)
  let X := (i.gammaL k l m * right a.disk i.leftPart k l m)⁻¹ * left i.leftPart k l m
  have geo := a.cut.geometric F.cell D r
  have u : S ⊆ A := Finset.inter_subset_left
  have v : T ⊆ A := Finset.inter_subset_left
  have base (x y : B) : LocalEven (T.sup n) (R x y) := (hf.2.2 x y).2.2.1.local_value
  have w := left_triple ha hf k l m
  obtain ⟨eq,gl,gr⟩ := hg k l m
  have ll : LocalEven (S.sup n) (i.gammaL k l m) :=
    gl.mono (Finset.sup_mono (a.cut.cap_first F.cell hd I hf.1))
  have rr : LocalEven (T.sup n) (i.gammaR k l m) :=
    gr.mono (Finset.sup_mono (a.cut.cap_last F.cell hd hf.2.1))
  have x₁ : LocalEven ((patch A S (3*(r*r))).sup n) X := by
    have p := (hf.2.2 k l).2.1.local_value.mul (hf.2.2 (k*l) m).2.1.local_value
    exact (((ll.mono (Finset.sup_mono (patch_base u _))).mul w).inv.mul
      (p.mono (Finset.sup_mono (patch_base u _)))).mono (Finset.sup_mono (patch_mono (by omega)))
  have x₂ : LocalEven ((patch A T (3*(r*r))).sup n) X := by
    have sep := a.cut.far_first F.cell hd hI hf.2.1 (by omega : r*r+0 ≤ 11*(r*r))
    have comm := w.commute (gr.mono (Finset.sup_mono (patch_base Finset.inter_subset_left 0)))
      (geo.separated.on_sets sep)
    have t := (ha.2 k).1.both.transport geo v (base l m)
    have t' := (hf.left_range k (l*m)).inv.on_patch geo t
    have j := (hf.left_range (k*l) m).inv.transport geo v (base k l)
    have sub := Finset.sup_mono (f := n) (patch_base v (3*(r*r)))
    unfold X
    rw [quotient_right (R := R) (fun x y ↦ (hf.2.2 x y).2.2.2) k l m eq.symm comm.symm]
    exact ((rr.mono sub).mul ((t'.mono (Finset.sup_mono (patch_mono (by omega)))).mul
      ((base k (l*m)).mono sub))).mul ((j.mono (Finset.sup_mono (patch_mono (by omega)))).mul
        ((base (k*l) m).mono sub)).inv
  exact (LocalEven.inter_sites geo.separated x₁ x₂).mono
    (Finset.sup_mono (a.cut.joint_cap F.cell hd hI hf.1))

end Onsiteability.IntervalChoice
