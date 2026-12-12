import Onsiteability.Withhold

/-!
# Spectator implication for an actual splitting section

When the chosen lifts multiply exactly, the parity-kernel representation
acts trivially on them. Its value on the central parity is nevertheless
the full grading on the new modes. The same interval witnesses now work
with honest post-defect extension.
-/

noncomputable section
namespace Onsiteability.Late

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} (he : Central e) (hs : ∀ g h, omega s g h = 1)

include hs in
theorem multiplier_constant (g : G) (b : B) : multiplier s g b = multiplier s g 1 := by
  have h := multiplier_spec s g 1
  rw [lift_one,mul_one,mul_one] at h
  apply multiplier_unique
  conv_lhs => lhs; rw [h]
  rw [mul_assoc,lift_mul,hs,map_one,one_mul]

def projection (he : Central e) (hs : ∀ g h, omega s g h = 1) : G →* Bit where
  toFun g := multiplier s g 1
  map_one' := multiplier_one _ _
  map_mul' g k := by rw [multiplier_mul s he,multiplier_constant hs g]

theorem projection_lift (g : B) : projection he hs (lift s g) = 1 := by
  change multiplier s (lift s g) 1 = 1
  exact multiplier_unique s _ _ (by simp)

def companion (R : Region) : G →* U := (kernelRep R).comp (projection he hs)

theorem companion_onsite (R : Region) : Onsite e R (companion he hs R) := by
  refine ⟨fun g ↦ kernelRep_local R _,?_⟩
  change kernelRep R (multiplier s (parity e) 1) = _
  rw [multiplier_parity]
  rfl

theorem companion_section (R : Site → Region) (l : List Site) (g : B) :
    onsiteProduct l (fun i ↦ companion he hs (R i)) (lift s g) = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change kernelRep (R i) (projection he hs (lift s g)) *
      onsiteProduct l (fun j ↦ companion he hs (R j)) (lift s g) = 1
    rw [projection_lift,map_one,ih,one_mul]

include he hs in
theorem Vanishing.after_of_split {F : Family G} (h : Vanishing s F) :
    After.Vanishing true s F := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun D hD ↦ ?_⟩
  obtain ⟨a,ha,hb,hi⟩ := h D hD
  let p := restore F.cell ha.1
  let v := fun i ↦ companion he hs (p.add i)
  refine ⟨original a,boson_resources _,ha.original_agrees,initial_index ha hb,p,v,
    fun i _ ↦ companion_onsite he hs _,fun g k ↦ ?_,?_⟩
  · rw [original_defect]
    exact (hb g k).2
  · have heq : After.extended s (original a) p v = a := by
      have ht (l : List Site) (g : B) : onsiteProduct l v (lift s g) = 1 :=
        companion_section he hs p.add l g
      simp only [After.extended,ht,mul_one]
      rfl
    rw [heq]
    exact hi

end Onsiteability.Late
