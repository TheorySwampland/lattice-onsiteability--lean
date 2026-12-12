/- Google DeepMind formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
   PaperLib/Analysis/CStarAlgebra/FiniteDimensional.lean lines 700–878.
   Apache-2.0, see PaperLib/LICENSE. Split across modules, imports
   reduced to the selected results and helper visibility adjusted. -/
module

public import PaperLib.Analysis.CStarAlgebra.FiniteUnits

@[expose] public section

namespace CStarAlgebra

open scoped Matrix.Norms.L2Operator Matrix

/-! ### Central Corners and Full Artin--Wedderburn Decomposition -/

section ArtinWedderburn

section CentralCorner

variable {A : Type*} [CStarAlgebra A]

def IsMinCentralStarProj (z : A) : Prop :=
  IsStarProjection z ∧ z ∈ Subsemigroup.center A ∧ z ≠ 0 ∧
    ∀ q₁ q₂ : A, IsStarProjection q₁ → q₁ ∈ Subsemigroup.center A →
      IsStarProjection q₂ → q₂ ∈ Subsemigroup.center A →
      q₁ * q₂ = 0 → z = q₁ + q₂ → q₁ = 0 ∨ q₂ = 0

def centralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x : A | z * x = x}
  mul_mem' {x y} hx hy := by
    change z * (x * y) = x * y
    rw [← mul_assoc, hx]
  add_mem' {x y} hx hy := by
    change z * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero z
  smul_mem' c {x} hx := by
    change z * (c • x) = c • x
    rw [mul_smul_comm, hx]
  star_mem' {x} hx := by
    change z * star x = star x
    calc
      z * star x = star x * z := (Subsemigroup.mem_center_iff.mp hzc (star x)).symm
      _ = star (z * x) := by rw [star_mul, hz.isSelfAdjoint.star_eq]
      _ = star x := by rw [hx]

instance isClosed_centralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : IsClosed (centralCorner hz hzc : Set A) :=
  isClosed_eq (continuous_const_mul z) continuous_id

instance instOneCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : One (centralCorner hz hzc) where
  one := ⟨z, hz.isIdempotentElem.eq⟩

noncomputable instance instRingCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : Ring (centralCorner hz hzc) where
  __ := (inferInstance : NonUnitalRing (centralCorner hz hzc))
  __ := instOneCentralCorner hz hzc
  one_mul x := Subtype.ext x.2
  mul_one x := Subtype.ext ((Subsemigroup.mem_center_iff.mp hzc x.1).trans x.2)

noncomputable instance instNormedRingCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : NormedRing (centralCorner hz hzc) where
  __ := instRingCentralCorner hz hzc
  __ := (inferInstance : NonUnitalNormedRing (centralCorner hz hzc))

noncomputable instance instAlgebraCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : Algebra ℂ (centralCorner hz hzc) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

noncomputable instance instNormedAlgebraCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : NormedAlgebra ℂ (centralCorner hz hzc) where
  __ := instAlgebraCentralCorner hz hzc
  norm_smul_le := norm_smul_le

noncomputable instance instCStarAlgebraCentralCorner {z : A} (hz : IsStarProjection z)
    (hzc : z ∈ Subsemigroup.center A) : CStarAlgebra (centralCorner hz hzc) where
  __ := instNormedRingCentralCorner hz hzc
  __ := instNormedAlgebraCentralCorner hz hzc
  __ := (inferInstance : NonUnitalCStarAlgebra (centralCorner hz hzc))

instance instFiniteDimensionalCentralCorner [FiniteDimensional ℂ A] {z : A}
    (hz : IsStarProjection z) (hzc : z ∈ Subsemigroup.center A) :
    FiniteDimensional ℂ (centralCorner hz hzc) :=
  FiniteDimensional.of_injective
    ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      centralCorner hz hzc →ₗ[ℂ] A)
    Subtype.val_injective

lemma exists_minCentralStarProj_partition [FiniteDimensional ℂ A] [Nontrivial A] :
    ∃ (k : ℕ) (_ : NeZero k) (z : Fin k → A),
      (∀ i, IsMinCentralStarProj (z i)) ∧ Pairwise (fun i j ↦ z i * z j = 0) ∧ ∑ i, z i = 1 := by
  have h1 : (1 : A) ∈ Subsemigroup.center A := Subsemigroup.mem_center_iff.mpr fun a ↦ by simp
  obtain ⟨k, hk, z, hz_proj, hz_cent, hz_ne, hz_min, hz_orth, hz_sum⟩ :=
    exists_max_orthogonal_partition (A := A) (· ∈ Subsemigroup.center A) h1
  exact ⟨k, hk, z, fun i ↦ ⟨hz_proj i, hz_cent i, hz_ne i, hz_min i⟩, hz_orth, hz_sum⟩

lemma isSimpleRing_centralCorner_of_min [FiniteDimensional ℂ A] {z : A}
    (hz : IsMinCentralStarProj z) :
    IsSimpleRing (centralCorner hz.1 hz.2.1) := by
  let B := centralCorner hz.1 hz.2.1
  have hss : IsSemisimpleRing B := isSemisimpleRing_of_finiteDimensional
  have hnt : Nontrivial B := ⟨⟨1, 0, fun h ↦ hz.2.2.1 (congrArg Subtype.val h)⟩⟩
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨hnt, fun I hI_two ↦ ?_⟩
  obtain ⟨e, he_idem, hI_eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  let Iop : Ideal Bᵐᵒᵖ :=
    { carrier := {x : Bᵐᵒᵖ | x.unop ∈ I}
      add_mem' := fun hx hy ↦ I.add_mem hx hy
      zero_mem' := I.zero_mem
      smul_mem' := fun r {x} hx ↦ Ideal.mul_mem_right r.unop I hx }
  obtain ⟨fop, hfop_idem, hIop_eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent Iop
  let f : B := fop.unop
  have hf_idem : IsIdempotentElem f := by
    change f * f = f
    exact congrArg MulOpposite.unop hfop_idem.eq
  have hmem_right : ∀ x : B, x ∈ I → x * e = x := by
    intro x hx
    rw [hI_eq, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [mul_assoc, he_idem.eq]
  have hmem_left : ∀ x : B, x ∈ I → f * x = x := by
    intro x hx
    have hxop : MulOpposite.op x ∈ Iop := hx
    rw [hIop_eq, Ideal.mem_span_singleton'] at hxop
    obtain ⟨a, ha⟩ := hxop
    have hfa : f * a.unop = x := congrArg MulOpposite.unop ha
    rw [← hfa, ← mul_assoc, hf_idem.eq]
  have he_mem : e ∈ I := hI_eq ▸ Ideal.subset_span rfl
  have hf_mem : f ∈ I := by
    have hfop_mem : fop ∈ Iop := hIop_eq ▸ Ideal.subset_span rfl
    exact hfop_mem
  have hfe : f = e := (hmem_right f hf_mem).symm.trans (hmem_left e he_mem)
  have he_cent_B : e ∈ Subsemigroup.center B := by
    rw [Subsemigroup.mem_center_iff]
    intro b
    have heb : e * b * e = e * b := hmem_right (e * b) (Ideal.mul_mem_right b I he_mem)
    have hbe : f * (b * e) = b * e := hmem_left (b * e) (I.mul_mem_left b he_mem)
    rw [hfe, ← mul_assoc] at hbe
    exact hbe.symm.trans heb
  have he_proj_B : IsStarProjection e :=
    isStarProjection_of_isIdempotentElem_of_mem_center he_idem he_cent_B
  have he_proj_A : IsStarProjection (e : A) :=
    ⟨congrArg Subtype.val he_idem.eq, congrArg Subtype.val he_proj_B.isSelfAdjoint.star_eq⟩
  have he_cent_A : (e : A) ∈ Subsemigroup.center A := by
    rw [Subsemigroup.mem_center_iff]
    intro a
    have hza : z * a ∈ B := by
      change z * (z * a) = z * a
      rw [← mul_assoc, hz.1.isIdempotentElem.eq]
    have hez : (e : A) * z = (e : A) :=
      (Subsemigroup.mem_center_iff.mp hz.2.1 (e : A)).trans e.2
    have hcommB : (⟨z * a, hza⟩ : B) * e = e * ⟨z * a, hza⟩ :=
      Subsemigroup.mem_center_iff.mp he_cent_B ⟨z * a, hza⟩
    have hcommA : (z * a) * (e : A) = (e : A) * (z * a) := congrArg Subtype.val hcommB
    calc
      a * (e : A) = a * (z * (e : A)) := by rw [e.2]
      _ = (a * z) * (e : A) := by rw [mul_assoc]
      _ = (z * a) * (e : A) := by rw [Subsemigroup.mem_center_iff.mp hz.2.1 a]
      _ = (e : A) * (z * a) := hcommA
      _ = ((e : A) * z) * a := by rw [mul_assoc]
      _ = (e : A) * a := by rw [hez]
  let q₂B : B := 1 - e
  have hq₂_proj_B : IsStarProjection q₂B := he_proj_B.one_sub
  have hq₂_proj_A : IsStarProjection (q₂B : A) :=
    ⟨congrArg Subtype.val hq₂_proj_B.isIdempotentElem.eq,
      congrArg Subtype.val hq₂_proj_B.isSelfAdjoint.star_eq⟩
  have hq₂_cent_A : (q₂B : A) ∈ Subsemigroup.center A := by
    rw [Subsemigroup.mem_center_iff]
    intro a
    change a * (z - (e : A)) = (z - (e : A)) * a
    rw [mul_sub, sub_mul, Subsemigroup.mem_center_iff.mp hz.2.1 a,
      Subsemigroup.mem_center_iff.mp he_cent_A a]
  have horthA : (e : A) * (q₂B : A) = 0 :=
    congrArg Subtype.val he_proj_B.mul_one_sub_self
  have hsplitA : z = (e : A) + (q₂B : A) := by
    change z = (e : A) + (z - (e : A))
    abel
  rcases hz.2.2.2 (e : A) (q₂B : A) he_proj_A he_cent_A hq₂_proj_A hq₂_cent_A horthA hsplitA with
    he0 | hq₂0
  · left
    have heB0 : e = 0 := Subtype.ext he0
    simp [hI_eq, heB0]
  · right
    have heB1 : e = 1 := by
      apply Subtype.ext
      have hsub : z - (e : A) = 0 := hq₂0
      exact (sub_eq_zero.mp hsub).symm
    simp [hI_eq, heB1]

end CentralCorner

end ArtinWedderburn
end CStarAlgebra
