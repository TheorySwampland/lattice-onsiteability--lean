import Onsiteability.PhysicalCut

/-!
# Localizing a disk conjugation on its particular input

We first compare each lift with a physical reference. The reference
need not have trivial boundary defects. On the image of the narrower
belt its conjugation can be truncated to the wider belt.
-/

noncomputable section
namespace Onsiteability

variable {n : Site → Region} {D : Disk} {d : Cut} {r m j k R : ℕ} {u v : U} {C : Circuit}

theorem Cut.patch_belt (e : k+8*j ≤ R) :
    patch d.inside (d.belt D k) j ⊆ d.belt D R := by
  intro y hy
  obtain ⟨a,x,hx,h⟩ := mem_patch.mp hy
  exact Finset.mem_inter.mpr ⟨a,Disk.collar_close (Finset.mem_inter.mp hx).2 h e⟩

theorem Bidirectional.belt (h : Bidirectional n d.inside j u) (g : Geometric n)
    (e : k+8*j ≤ R) (v' : LocalEven ((d.belt D k).sup n) v) :
    LocalEven ((d.belt D R).sup n) (Onsiteability.act u v) :=
  (h.transport g Finset.inter_subset_left v').mono (Finset.sup_mono (Cut.patch_belt e))

theorem ValidCircuit.act_belt (h : ValidCircuit n d.inside 0 m C) (g : Geometric n)
    (e : k+8*(m*m) ≤ R) (v' : LocalEven ((d.belt D k).sup n) v) :
    act (value C) v = act (value (cutoff (d.belt D R) C)) v := by
  have hv := v'.mono (Finset.sup_mono
    (patch_base (show d.belt D k ⊆ d.inside from Finset.inter_subset_left) 0))
  have e' : k+8*(0+m*m) ≤ R := by simpa using e
  exact Subtype.ext (h.patch g.separated (Finset.Subset.refl d.inside)
    (fun _ hx _ ↦ Cut.patch_belt e' hx) hv.1).2

theorem physical_quotient (wc : ValidCircuit n d.inside 0 m C) (g : Geometric n)
    (p : LocalEven ((d.belt D m).sup n) ((value C)⁻¹ * u))
    (q : LocalEven ((d.belt D m).sup n) ((value C)⁻¹ * v)) :
    LocalEven ((d.belt D (m+8*(m*m))).sup n) (v*u⁻¹) := by
  have u' := (diskQCA_of_circuit g wc).both.belt g le_rfl (q.mul p.inv)
  rw [show act (value C) ((value C)⁻¹*v*((value C)⁻¹*u)⁻¹) = v*u⁻¹ by
    unfold act; group] at u'
  exact u'

/-- A single localized implementer works for all inputs on the indicated belt. -/
theorem physical_conjugator (wc : ValidCircuit n d.inside 0 m C) (g : Geometric n)
    (p : LocalEven ((d.belt D m).sup n) ((value C)⁻¹ * u))
    (hu : Bidirectional n d.inside (m*m) u) (hR : m+16*(m*m) ≤ R) :
    ∃ t : U, LocalEven ((d.belt D R).sup n) t ∧ Bidirectional n d.inside (3*(m*m)) t ∧
      ∀ z : U, LocalEven ((d.belt D (m+8*(m*m))).sup n) z → act t z = act u z := by
  let v := (value C)⁻¹ * u
  let w := value (cutoff (d.belt D R) C)
  have h := cutoff_valid wc (d.belt D R)
  have hv : LocalEven ((d.belt D R).sup n) v :=
    p.mono (Finset.sup_mono (Cut.belt_mono (by omega)))
  have hw := diskQCA_of_circuit (A := d.inside) g
    (h.enlarge (Finset.coe_subset.mpr Finset.inter_subset_left))
  refine ⟨w*v,h.local_value.mul hv,?_,fun z hz ↦ ?_⟩
  · exact (hw.both.mul ((diskQCA_of_circuit g wc).both.inv.mul hu g) g).widen (by omega)
  · have m' := p.mono (Finset.sup_mono (Cut.belt_mono (Nat.le_add_right m (8*(m*m)))))
    have h' : LocalEven ((d.belt D (m+8*(m*m))).sup n) (act v z) :=
      (m'.mul hz).mul m'.inv
    have f : act (value C) (act v z) = act w (act v z) :=
      wc.act_belt g (by omega) h'
    rw [← act_act,← f,act_act,show value C * v = u from mul_inv_cancel_left _ _]

end Onsiteability
