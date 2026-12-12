import Onsiteability.RimWindow

/-!
# Index of a transported factor

At the top cut one extra register enters the output band. Supplying
the exterior of the left band erases the other end of the finite
input window.
-/

noncomputable section
namespace Onsiteability

namespace Cut

theorem ratio_extra {u : U} {L I O V X : Region}
    (eq : image u (localAlg L) ⊔ localAlg O = localAlg (V ⊔ X) ⊔ localAlg O)
    (sep : Disjoint I O) (d : Disjoint V X) (le : V ⊔ X ≤ I) :
    ratio u L I O V = (states X : ℚ)^2 := by
  have e : edge u L I O = localAlg (V ⊔ X) := by
    rw [edge,support,eq]
    exact intersection (local_sup I O) (graded_local I) (graded_local O) (local_pair sep)
      (localAlg_mono le) (graded_local _)
  have v : (states V : ℚ) ≠ 0 := by exact_mod_cast (states_pos V).ne'
  rw [ratio,e,local_finrank,states_sup d,Nat.cast_pow,Nat.cast_mul,mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 v)]

end Cut

namespace Tangent
open Cut

variable {n : ℕ} {u : U} {t : Site → Region}

theorem shift_top (hn : threshold 8 ≤ n) (a : ↥(rim n)) :
    a.val ∈ row 0 16 ↔ (step n a).val ∈ row (-1) 15 := by
  have h := mem_rim.mp a.property
  have l := rim_room hn
  rw [row_mem,step_val,row_mem]
  unfold nextSite
  split_ifs <;> simp only <;> omega

theorem shift_ratio (h : Geometric t) (pn : 0 < n) (hn : threshold 8 ≤ n)
    (p : Permutes (rim n) t u (step n)) :
    (belt n 1 h pn).flow u 8 (between n 0) = (states (t (-1,-1)) : ℚ)^2 := by
  have e := p.maps (row_sub hn (by decide : -24 ≤ (0:ℤ)) (by decide : (16:ℤ) ≤ 24))
    (row_sub hn (by decide : -24 ≤ (-1:ℤ)) (by decide : (15:ℤ) ≤ 24)) (shift_top hn)
  rw [rim_ratio h pn hn]
  apply ratio_extra
  · have v : row (-1) 15 ∪ row 8 24 = (row 0 8 ∪ {(-1,-1)}) ∪ row 8 24 := by
      ext x
      simp only [Finset.mem_union,row_mem,Finset.mem_singleton,Prod.ext_iff]
      omega
    have z := congrArg (fun A : Finset Site ↦ A.sup t) v
    simp only [Finset.sup_union,Finset.sup_singleton] at z
    rw [e,local_sup,local_sup,z]
  · refine Prod.disjoint_iff.mpr (h.separated.on_sets (Finset.disjoint_left.mpr ?_))
    intro x a b
    rw [row_mem] at a b
    omega
  · apply Finset.disjoint_sup_left.mpr
    intro x hx
    apply h.separated
    rw [row_mem] at hx
    exact fun z ↦ by rw [z] at hx; simp at hx
  · refine sup_le (Finset.sup_mono ?_) (Finset.le_sup (row_mem.mpr ?_))
    · intro x hx
      rw [row_mem] at hx ⊢
      omega
    · decide

theorem shift_range (h : Geometric t) (pn : 0 < n) (hn : threshold 8 ≤ n)
    (l : LocalEven ((rim n).sup t) u) (p : Permutes (rim n) t u (step n)) :
    (belt n 1 h pn).Range u 8 := by
  have a := p.propagation h l step_near
  have e := belt_step h pn (by have := rim_room hn; omega : 2*1 ≤ n) 1
  exact ⟨Cut.preserves_even l.2,e.propagate (by norm_num) h l a.forward,
    e.propagate (by norm_num) h l.inv a.backward⟩

theorem shift_flow (h : Geometric t) (pn : 0 < n) (hn : threshold 8 ≤ n)
    (l : LocalEven ((rim n).sup t) u) (p : Permutes (rim n) t u (step n)) (a : ℝ) :
    (belt n 1 h pn).flow u 8 a = (states (t (-1,-1)) : ℚ)^2 :=
  ((shift_range h pn hn l p).uniform (by norm_num) (rim_period hn) a (between n 0)).trans
    (shift_ratio h pn hn p)

end Tangent
end Onsiteability
