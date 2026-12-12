import Onsiteability.Patch
import Onsiteability.PlaneLimit
import Onsiteability.Grading

/-!
# The induced action on the full graded quasi-local algebra

Every admissible periodic input determines a unique group action. On each finite
input its value is eventually the literal finite conjugation, and the parity
element acts by the grading automorphism, also on odd inputs. No plane action
or compatibility condition has to be supplied to the statement separately.
-/

noncomputable section
namespace Onsiteability

open Filter Topology

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {F : Family G}

theorem Admissible.localTail (h : Admissible e F) : LocalTail F := by
  intro g X hx
  obtain ⟨S, _, hX⟩ := hx
  obtain ⟨k, hk⟩ := within_box S
  obtain ⟨N, _, hN⟩ := h.patch g k
  obtain ⟨L, hL⟩ := compatible_large F.cell.positive N
  exact ⟨_, (hN L hL X (localAlg_mono (Finset.sup_mono hk) hX)).2⟩

theorem Admissible.local_parity (h : Admissible e F) {X : Op}
    (hx : LocalIn F.cell.net Set.univ X) : PlaneValue F (parity e) X (grade X) := by
  obtain ⟨N, r, hv⟩ := h
  obtain ⟨S, _, hX⟩ := hx
  obtain ⟨k, hk⟩ := within_box S
  refine ⟨max N (2*k+1), fun L hL ↦ ?_⟩
  obtain ⟨hn, hl⟩ := max_le_iff.mp hL.2.1
  rw [(hv L ⟨hL.1, hn, hL.2.2⟩).2.2.2]
  exact regionParity_conjugate (localAlg_mono (Finset.sup_mono (hk.trans (box_subset hl))) hX)

/-- The actual plane algebra. Its multiplication is operator multiplication. -/
abbrev Plane (F : Family G) : Type := quasiLocal F.cell.net

/-- Compatible torus conjugations converge to this map on the whole plane algebra. -/
def IsLimit (F : Family G) (f : G → Plane F → Plane F) : Prop :=
  ∀ g X, Tendsto (fun n ↦ trial F g n X.val) atTop (𝓝 (f g X).val)

variable {f : G → Plane F → Plane F}

theorem IsLimit.one (ht : IsLimit F f) (h : Admissible e F) (X : Plane F) :
    f 1 X = X := by
  obtain ⟨N, r, hv⟩ := h
  apply Subtype.ext
  refine tendsto_nhds_unique (ht 1 X) (tendsto_const_nhds.congr' ?_)
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  change X.val = trial F 1 n X.val
  rw [trial, (hv _ (size_large F hn)).2.2.1, conjugate_one]

theorem IsLimit.mul (ht : IsLimit F f) (h : Admissible e F) (g k : G) (X : Plane F) :
    f (g*k) X = f g (f k X) := by
  obtain ⟨N, r, hv⟩ := h
  apply Subtype.ext
  have hz := trial_vary (ht k X) (ht g (f k X))
  refine tendsto_nhds_unique (ht (g*k) X) (hz.congr' ?_)
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  simp only [trial, ← conjugate_mul, (hv _ (size_large F hn)).2.1]

omit [Group G] in
theorem IsLimit.dist_eq (ht : IsLimit F f) (g : G) (X Y : Plane F) :
    dist (f g X).val (f g Y).val = dist X.val Y.val := by
  refine tendsto_nhds_unique ((ht g X).dist (ht g Y)) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n ↦ ((op_isometry (trial F g n)).dist_eq X.val Y.val).symm

theorem IsLimit.grading (ht : IsLimit F f) (h : Admissible e F) (X : Plane F) :
    (f (parity e) X).val = grade X.val := by
  by_contra hne
  let ε := dist (f (parity e) X).val (grade X.val)
  have he : 0 < ε := dist_pos.mpr hne
  obtain ⟨Y, hY, hd⟩ := local_approx X.property (half_pos he)
  let Z : Plane F := ⟨Y, hY.quasi⟩
  have heq : (f (parity e) Z).val = grade Z.val :=
    tendsto_nhds_unique (ht _ Z) (h.local_parity hY).tendsto
  have hle := dist_triangle (f (parity e) X).val (f (parity e) Z).val (grade X.val)
  rw [ht.dist_eq, heq, (op_isometry grade).dist_eq, dist_comm Z.val] at hle
  exact (not_lt.mpr hle) (lt_of_lt_of_eq (add_lt_add hd hd) (add_halves ε))

/-- Limits respect the star-algebra structure. The exact group law supplies both inverses. -/
def IsLimit.equiv (ht : IsLimit F f) (h : Admissible e F) (g : G) :
    Plane F ≃⋆ₐ[ℂ] Plane F where
  toFun := f g
  invFun := f g⁻¹
  left_inv X := (ht.mul h g⁻¹ g X).symm.trans ((congrArg (fun b ↦ f b X)
    (inv_mul_cancel g)).trans (ht.one h X))
  right_inv X := (ht.mul h g g⁻¹ X).symm.trans ((congrArg (fun b ↦ f b X)
    (mul_inv_cancel g)).trans (ht.one h X))
  map_mul' X Y := Subtype.ext (tendsto_nhds_unique (ht g (X*Y))
    (((ht g X).mul (ht g Y)).congr' (Eventually.of_forall fun n ↦
      (map_mul (trial F g n) X.val Y.val).symm)))
  map_add' X Y := Subtype.ext (tendsto_nhds_unique (ht g (X+Y))
    (((ht g X).add (ht g Y)).congr' (Eventually.of_forall fun n ↦
      (map_add (trial F g n) X.val Y.val).symm)))
  map_smul' c X := Subtype.ext (tendsto_nhds_unique (ht g (c • X))
    (((ht g X).const_smul c).congr' (Eventually.of_forall fun n ↦
      (map_smul (trial F g n) c X.val).symm)))
  map_star' X := Subtype.ext (tendsto_nhds_unique (ht g (star X))
    ((ht g X).star.congr' (Eventually.of_forall fun n ↦
      (map_star (trial F g n) X.val).symm)))

/-- Group action obtained from compatible limits. -/
def IsLimit.action (ht : IsLimit F f) (h : Admissible e F) :
    G →* (Plane F ≃⋆ₐ[ℂ] Plane F) where
  toFun := ht.equiv h
  map_one' := StarAlgEquiv.ext (ht.one h)
  map_mul' g k := StarAlgEquiv.ext (ht.mul h g k)

/-- No extra assumption on the existence of an action is needed in the Atlas statement. -/
theorem Admissible.induces (h : Admissible e F) :
    ∃ α : G →* (Plane F ≃⋆ₐ[ℂ] Plane F), Induces e F α := by
  choose f ht using fun g (X : Plane F) ↦ h.localTail.limit h g X
  have H : IsLimit F f := ht
  refine ⟨H.action h, ?_, H.grading h⟩
  intro g X hX
  obtain ⟨Y, hy⟩ := h.localTail g X hX
  have he : (f g ⟨X, hX.quasi⟩).val = Y := tendsto_nhds_unique (H g _) hy.tendsto
  change PlaneValue F g X (f g ⟨X, hX.quasi⟩).val
  rw [he]
  exact hy

/-- Closedness needed by the C⋆-algebra instance on the full plane. -/
instance quasiLocal_closed (net : Site → Region) : IsClosed (quasiLocal net : Set Op) :=
  StarSubalgebra.isClosed_topologicalClosure _

omit [Group G] in
/-- An isometry on the full algebra is determined by its local values. -/
theorem plane_ext {a b : Plane F ≃⋆ₐ[ℂ] Plane F}
    (h : ∀ X (hx : LocalIn F.cell.net Set.univ X),
      (a ⟨X, hx.quasi⟩).val = (b ⟨X, hx.quasi⟩).val) : a = b := by
  have ha : Isometry a := NonUnitalStarAlgHom.isometry a.toStarAlgHom a.injective
  have hb : Isometry b := NonUnitalStarAlgHom.isometry b.toStarAlgHom b.injective
  apply StarAlgEquiv.ext
  intro X
  by_contra hne
  let ε := dist (a X) (b X)
  have he : 0 < ε := dist_pos.mpr hne
  obtain ⟨Y, hY, hd⟩ := local_approx X.property (half_pos he)
  let Z : Plane F := ⟨Y, hY.quasi⟩
  have hz : a Z = b Z := Subtype.ext (h Y hY)
  have hle := dist_triangle (a X) (a Z) (b X)
  rw [ha.dist_eq, hz, hb.dist_eq, dist_comm Z] at hle
  have hd' : dist X Z < ε/2 := hd
  exact (not_lt.mpr hle) (lt_of_lt_of_eq (add_lt_add hd' hd') (add_halves ε))

theorem Admissible.unique_action (h : Admissible e F) :
    ∃! α : G →* (Plane F ≃⋆ₐ[ℂ] Plane F), Induces e F α := by
  obtain ⟨α, hα⟩ := h.induces
  refine ⟨α, hα, fun β hβ ↦ MonoidHom.ext fun g ↦ plane_ext fun X hX ↦ ?_⟩
  exact (hβ.1 g X hX).unique (hα.1 g X hX)

end Onsiteability
