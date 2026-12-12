import Onsiteability.FaceIndex

/-!
# The unwrapped interior of the actual torus cutoff

Only the distance to the edge and the uniform circuit size enter the
interior bound. Every local operator of the inset is tested at once.
-/

noncomputable section
namespace Onsiteability

variable {L k a r n : ℕ} {C : Circuit} {t : Site → Region}

theorem square_cutoff (g : Separated t) (v : ValidCircuit t (torus L) L k C)
    (b : Tangent.square n ⊆ box a) (p : 2*(a+k) < L) (h : k*k ≤ r) :
    Cut.AgreesOn (value (cutoff (Tangent.square n) C)) (value C)
      ((Tangent.inset n r).sup t) := by
  let I := Tangent.inset n r
  let A := fun i ↦ patch (torus L) I (i*k)
  have sub : I ⊆ torus L := (Tangent.inset_sub n r).trans (b.trans (box_subset (by omega)))
  have low (i : ℕ) (hi : i ≤ C.length) : A i ⊆ Tangent.square n := by
    intro y hy
    obtain ⟨_,x,hx,hxy⟩ := mem_patch.mp hy
    exact Tangent.inset_close hx ((Nat.mul_le_mul_right _ (hi.trans v.1)).trans h) hxy
  have cone : LightCone L k (torus L) (Tangent.square n) C.length A := by
    refine ⟨low,fun i hi ↦ ⟨patch_mono (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩⟩
    intro x hx y hy hxy
    have m := close_of_near_box (b (low i hi.le hx)) hy hxy p
    obtain ⟨_,z,hz,e⟩ := mem_patch.mp hx
    refine mem_patch.mpr ⟨hy,z,hz,?_⟩
    rw [Nat.succ_mul]
    exact close_add e m
  intro X hx
  have z : X ∈ localAlg ((A 0).sup t) :=
    localAlg_mono (Finset.sup_mono (patch_base sub _)) hx
  exact (circuit_lightCone g v.2 cone z).2.symm

namespace Face
open Tangent
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G}

theorem interior_tail (h : Admissible e f) (s : Section e) :
    ∃ k : ℕ, ∀ n, ∃ N, ∀ L, Compatible f.cell.q N L →
      square n ⊆ torus L ∧ ∃ F : G →* U,
        Onsite e ((torus L).sup f.cell.net) F ∧ (∀ g, F g = f.op L g) ∧
        ∀ g, Cut.AgreesOn (value (f.truncated s L (square n) g)) (F (lift s g))
          ((inset n (k+1)).sup f.cell.net) := by
  obtain ⟨M,k,H⟩ := h
  refine ⟨k*k,fun n ↦ ?_⟩
  obtain ⟨a,ha⟩ := within_box (square n)
  refine ⟨max M (2*(a+k)+1),fun L hL ↦ ?_⟩
  obtain ⟨m,p⟩ := max_le_iff.mp hL.2.1
  obtain ⟨v,t,o,hp⟩ := H L ⟨hL.1,m,hL.2.2⟩
  let F : G →* U := ⟨⟨f.op L,o⟩,fun x y ↦ (t x y).symm⟩
  refine ⟨ha.trans (box_subset (by omega)),F,⟨fun g ↦ (v g).2.local_value,hp⟩,
    fun _ ↦ rfl,fun g ↦ ?_⟩
  by_cases x : g = 1
  · subst g
    rw [lift_one,map_one,Family.truncated_one]
    exact fun _ _ ↦ rfl
  rw [Family.truncated,ite_eq_right x]
  exact square_cutoff f.cell.separated (v (lift s g)).2 ha p (Nat.le_succ _)

end Face
end Onsiteability
