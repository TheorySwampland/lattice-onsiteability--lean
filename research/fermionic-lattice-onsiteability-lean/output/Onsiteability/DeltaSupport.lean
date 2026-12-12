import Onsiteability.CapSplit

/-!
# Automatic physical bounds for the two factors of equation (60)

The old selected cut gives the left discrepancy. Its quotient in the
total discrepancy is computed using a second, rightward division of
the same input. Both estimates use the original disk and interval.
-/

noncomputable section
namespace Onsiteability

theorem difference_tail {A : Type} [Group A] (F H u v : A) :
    (act F u * (act H u)⁻¹)⁻¹ * (act F (u*v) * (act H (u*v))⁻¹) =
      act (act H u * F) v * (act (act H u * H) v)⁻¹ := by
  unfold act
  group

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B}

theorem discrepancy_at (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h k l : B) {u v : U}
    (z : i.interval a D r I k l = u*v)
    (p : LocalEven ((a.cut.leftArena F.cell hd I).sup (a.cut.net D r F.cell)) u)
    (q : LocalEven ((a.cut.rightArena F.cell hd I).sup (a.cut.net D r F.cell)) v) :
    i.deltaL a D r I g h k l =
      act (i.interval a D r I g h * a.disk (g*h)) u * (act (a.disk g * a.disk h) u)⁻¹ := by
  obtain ⟨x,y⟩ := hf.local_halves hd k l
  have w := (hf.2.2 k l).2.2.2.symm.trans z
  have t := factor_difference x y p q w (a.cut.arena_inter F.cell hd I hI)
  exact difference_invariant (interior_action hd hI ha hb hf g h t)

theorem delta_left (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h k l : B) :
    LocalEven ((a.cut.capSites D (2*bufferNat r) I.start).sup (a.cut.net D r F.cell))
      (i.deltaL a D r I g h k l) := by
  obtain ⟨u,v,z,p,q,_,e,_⟩ := hf.split_caps hd le_rfl (by linarith [hI.1,buffer_pos r]) k l
  rw [discrepancy_at hd hI ha hb hf g h k l z p q]
  have geo := a.cut.geometric F.cell D r
  have step := bufferNat_step r
  exact ((interval_disk_range ha hf g h).at_cap geo (e rfl) (by omega) hd.cap_room).mul
    ((pair_range ha g h).at_cap geo (e rfl) (by omega) hd.cap_room).inv

theorem delta_right (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h k l : B) :
    LocalEven ((a.cut.capSites D (2*bufferNat r) (I.start+I.length)).sup (a.cut.net D r F.cell))
      ((i.deltaL a D r I g h k l)⁻¹ *
        delta a.disk (i.interval a D r I) (i.interval a D r I) g h k l) := by
  obtain ⟨u,v,z,p,q,b,_,e⟩ := hf.split_caps hd
    (by linarith [hI.1,buffer_pos r] : buffer r/2 ≤ I.length-buffer r) (by linarith) k l
  rw [discrepancy_at hd hI ha hb hf g h k l z p q,delta,z,difference_tail]
  have geo := a.cut.geometric F.cell D r
  have step := bufferNat_step r
  have both := pair_range ha g h
  have c := both.act b geo
  exact ((c.mul (interval_disk_range ha hf g h) geo).at_cap geo (e rfl) (by omega) hd.cap_room).mul
    ((c.mul both geo).at_cap geo (e rfl) (by omega) hd.cap_room).inv

end IntervalChoice
end Onsiteability
