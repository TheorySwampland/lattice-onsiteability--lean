import Onsiteability.PassageArc

/-!
# Split the actual wider cutoff into controlled halves

Each half has its end part on the left of its product. Reversing the
right circuit before the second division ensures the required order.
-/

noncomputable section
namespace Onsiteability.Passage
variable (p : Passage)

def truncated (C : Circuit) :=
  value (cutoff (p.original.slice (p.a-10*p.w) (p.b+10*p.w)) C)

def Interior (x : ℝ) (u : U) :=
  ∃ l m : U, u = l*m ∧ p.Local 12 x x l ∧
    LocalEven ((p.d.middle p.D p.r p.I).sup p.n) m ∧
    (x = p.a → p.Local 1 p.a p.mid m) ∧ (x = p.b → p.Local 1 p.mid p.b m)

structure Division (u l v : U) : Prop where
  eq : u = l*v
  left : p.Local 11 p.a p.mid l
  right : p.Local 11 p.mid p.b v
  whole : p.Local 11 p.a p.b u
  lm : p.Motion 1 l
  rm : p.Motion 1 v
  motion : p.Motion 1 u
  first : p.Interior p.a l
  last : p.Interior p.b v

theorem division {C : Circuit} (h : ValidCircuit p.n (p.d.belt p.D p.r) 0 p.r C) :
    ∃ l v, p.Division (p.truncated C) l v := by
  have c := cutoff_valid h (p.original.slice (p.a-10*p.w) (p.b+10*p.w))
  obtain ⟨u,v,e⟩ := p.room
  have f := p.pos
  obtain ⟨P,Q,hp,hq,z⟩ := p.arc_split
    (by linarith : p.a-10*p.w ≤ p.mid) (by linarith : p.mid ≤ p.b+10*p.w) c
  obtain ⟨X,Y,hx,hy,eq⟩ := p.arc_split
    (by linarith : p.a-10*p.w-p.w ≤ p.a+2*p.w) (by linarith : p.a+2*p.w ≤ p.mid+p.w) hp
  obtain ⟨T,Z,ht,hz,eq'⟩ := p.arc_split
    (by linarith : p.mid ≤ p.b-2*p.w) (by linarith : p.b-2*p.w ≤ p.b+10*p.w) hq.adj
  rw [adjCircuit_value] at eq'
  have g : value Q = (value Z)⁻¹ * (value T)⁻¹ := by rw [← mul_inv_rev,← eq',inv_inv]
  refine ⟨value P,value Q,⟨z,?_,?_,?_,p.arc_motion hp,p.arc_motion hq,p.arc_motion c,?_,?_⟩⟩
  · exact hp.local_value.mono (Finset.sup_mono (p.arc_sub (by decide : 1 ≤ 11)
      (by push_cast; linarith) (by push_cast; linarith)))
  · exact hq.local_value.mono (Finset.sup_mono (p.arc_sub (by decide : 1 ≤ 11)
      (by push_cast; linarith) (by push_cast; linarith)))
  · exact c.local_value.mono (Finset.sup_mono (p.arc_sub (by decide : 1 ≤ 11)
      (by push_cast; linarith) (by push_cast; linarith)))
  · refine ⟨value X,value Y,eq,?_,?_,fun _ ↦ ?_,fun h ↦ by linarith⟩
    · exact hx.local_value.mono (Finset.sup_mono (p.arc_sub (by decide : 1 ≤ 12)
        (by push_cast; linarith) (by push_cast; linarith)))
    · exact hy.local_value.mono (Finset.sup_mono (p.arc_middle (by linarith) (by linarith)))
    · exact hy.local_value.mono (Finset.sup_mono (p.arc_sub le_rfl
        (by push_cast; linarith) (by push_cast; linarith)))
  · refine ⟨(value Z)⁻¹,(value T)⁻¹,g,?_,?_,fun h ↦ by linarith,fun _ ↦ ?_⟩
    · exact hz.local_value.inv.mono (Finset.sup_mono (p.arc_sub (by decide : 1 ≤ 12)
        (by push_cast; linarith) (by push_cast; linarith)))
    · exact ht.local_value.inv.mono (Finset.sup_mono (p.arc_middle (by linarith) (by linarith)))
    · exact ht.local_value.inv.mono (Finset.sup_mono (p.arc_sub le_rfl
        (by push_cast; linarith) (by push_cast; linarith)))

end Onsiteability.Passage
