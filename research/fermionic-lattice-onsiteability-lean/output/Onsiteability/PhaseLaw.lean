import Onsiteability.FixedScalar
import Onsiteability.Transport
import Onsiteability.SpatialChange

/-!
# Deriving the scalar descent laws from exact unitary lifts

When every periodic label field occurs, an exact representation forces the
periodic scalar laws on all fields. The section multiplier contributes the
same operator on both sides. We keep the arbitrary volume scalar until the
normalization step.
-/

noncomputable section
namespace Onsiteability

theorem scalar_cancel {X : Op} (hx : X ≠ 0) {a b : Angle} (h : scalar a * X = scalar b * X) :
    a = b := by
  have hs : a.toMul.val • X = b.toMul.val • X := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact h
  have hz : (a.toMul.val - b.toMul.val) • X = 0 := by rw [sub_smul,hs,sub_self]
  exact Additive.toMul.injective (Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)))

theorem unitary_mul_ne {X : Op} (h : X ≠ 0) (u : U) : u.val * X ≠ 0 := by
  intro he
  have hh := congrArg (star u.val * ·) he
  rw [← mul_assoc, u.property.1, one_mul, mul_zero] at hh
  exact h hh

/-- Composition of two permutations carrying scalar discrepancies. -/
theorem scalar_step {A B V W : U} {X Y : Op} {a b : Angle}
    (ha : A.val * Y = scalar a * (V.val * Y))
    (hb : B.val * X = scalar b * (W.val * X))
    (hy : Y * (W.val * X) = W.val * X) :
    (A*B).val * X = scalar (a+b) * ((V*W).val * X) := by
  have hv : A.val * (W.val * X) = scalar a * (V.val * (W.val * X)) := by
    have he := congrArg (fun Z ↦ Z * (W.val * X)) ha
    simpa only [mul_assoc,hy] using he
  change A.val * B.val * X = scalar (a+b) * (V.val * W.val * X)
  rw [mul_assoc,hb,← mul_assoc,(scalar_comm _ _).symm.eq,mul_assoc,hv,
    ← mul_assoc,← scalar_add,add_comm,mul_assoc V.val]

variable {G B X : Type} [Group G] [Group B] [MulAction B X]
  {e : Extension G B} (s : Section e)

theorem scalar_section {A V : G →* U} (h : A (parity e) = V (parity e))
    {Y : Op} {a : Angle} (g k : B)
    (hs : (A (lift s (g*k))).val * Y = scalar a * ((V (lift s (g*k))).val * Y)) :
    (A (lift s g)*A (lift s k)).val * Y =
      scalar a * ((V (lift s g)*V (lift s k)).val * Y) := by
  rw [← map_mul, ← map_mul, lift_mul, map_mul, map_mul, agrees_kernel h]
  change (V (e.inl _)).val * (A _).val * Y = scalar a * ((V (e.inl _)).val * (V _).val * Y)
  rw [mul_assoc,hs,← mul_assoc,(scalar_comm _ _).symm.eq,mul_assoc,mul_assoc]

namespace Readout

variable {I : Type} [Fintype I] {L q m r : ℕ} {net : Site → Region}
  (p : Readout X I net L q m r)

/-- A full product label alphabet. The sparse label version of the sufficient
theorem does not need this hypothesis. -/
def Full : Prop := ∀ x, Density.Periodic m x → ∃ i, p.label i = x ∧ p.P i ≠ 0

include s in
/-- The input phase law is forced on every field by genuine multiplication of
the two unitary families on the same finite torus. -/
theorem phaseLaw (hfull : p.Full) {A V : G →* U} (hp : A (parity e) = V (parity e))
    (d : B → Density.Rule X Angle)
    (h : ∀ g, ∃ z : Angle, ∀ i, ∃ j,
        p.label j = e.rightHom g • p.label i ∧
        p.P j * ((V g).val * p.P i) = (V g).val * p.P i ∧
        (A g).val * p.P i = scalar (z + Density.total m (p.label i) (d (e.rightHom g))) *
          ((V g).val * p.P i)) :
    ∃ z : B → Angle, ∀ x, Density.Periodic m x → ∀ g k,
      Density.d₁ Density.trivial z g k + Density.total m x (Density.d₁ Density.pull d g k) = 0 := by
  choose z hz using h
  let w := fun g ↦ z (lift s g)
  let a := fun g i ↦ w g + Density.total m (p.label i) (d g)
  have ha (g : B) (i : I) :
      (A (lift s g)).val * p.P i = scalar (a g i) * ((V (lift s g)).val * p.P i) := by
    obtain ⟨_,_,_,hA⟩ := hz (lift s g) i
    rw [proj_lift] at hA
    exact hA
  refine ⟨w,fun x hx g k ↦ ?_⟩
  obtain ⟨i,rfl,hi⟩ := hfull x hx
  obtain ⟨j,hj,hy,_⟩ := hz (lift s k) i
  rw [proj_lift] at hj
  have hm := scalar_step (ha g j) (ha k i) hy
  have ht := scalar_section s hp g k (ha (g*k) i)
  have he : a g j + a k i = a (g*k) i :=
    scalar_cancel (unitary_mul_ne hi _) (hm.symm.trans ht)
  have hmove : Density.total m (p.label i) (Density.pull k (d g)) =
      Density.total m (k • p.label i) (d g) := by
    rw [Density.total, Density.commute_at
      (Density.square_comm (Density.pull_comm k Density.ex) (Density.pull_comm k Density.ey) m).symm,
      Density.evaluate_pull]
    rfl
  unfold a at he
  rw [hj] at he
  rw [Density.d₁,Density.trivial,Density.end_id,Density.d₁,
    Density.total_add,Density.total_sub,hmove]
  calc
    _ = (w g + Density.total m (k • p.label i) (d g) +
      (w k + Density.total m (p.label i) (d k))) -
      (w (g*k) + Density.total m (p.label i) (d (g*k))) := by abel
    _ = 0 := sub_eq_zero.mpr he

end Readout

variable {F : Family G} {d : B → Density.Rule X Angle}

theorem ScalarAt.recenter {L q m r : ℕ} (h : ScalarAt e F d L q m r) (z : B → Angle) :
    ScalarAt e F (Density.recenter d z) L q m r := by
  obtain ⟨b,v,u,hb,hv,n,p,hp⟩ := h
  refine ⟨b,v,u,hb,hv,n,p,fun g ↦ ?_⟩
  obtain ⟨a,ha⟩ := hp g
  refine ⟨a + m^2 • z (e.rightHom g),fun i ↦ ?_⟩
  obtain ⟨j,hj,ht,hA⟩ := ha i
  refine ⟨j,hj,ht,?_⟩
  rw [Density.recenter,Density.total_sub,Density.total_const,
    show ∀ x y : Angle, a + x + (y - x) = a+y from fun _ _ ↦ by abel,hA]

theorem FixedScalar.recenter (h : FixedScalar e F d) (z : B → Angle) :
    FixedScalar e F (Density.recenter d z) := by
  obtain ⟨q,M,r,hq,hd,hF⟩ := h
  exact ⟨q,M,r,hq,hd,fun m hm ↦ (hF m hm).recenter z⟩

/-- The fixed-periodic conclusion is invariant under label-independent shifts
of the density and under the particular choice of lifts. -/
theorem onsite_of_strong_trivial [Fintype B] (h : Admissible e F) (hs : FixedScalar e F d)
    (base : X → B) (hbase : ∀ g x, base (g • x) = g * base x)
    (hz : Density.StrongTrivial d) : StablyOnsite e F := by
  obtain ⟨z,a,b,c,hd,hc⟩ := hz
  exact fixed_scalar_sufficient h (hs.recenter z) base hbase hd hc

end Onsiteability
