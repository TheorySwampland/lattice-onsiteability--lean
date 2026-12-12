import Onsiteability.PackedTrial

/-! # Choosing the physical torus after both the disk and the color periods -/

noncomputable section
namespace Onsiteability

open Face
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G}
  {D : Disk} {r k n d t m : ℕ}

def Face.InputVolumes (f : Family G) (k : ℕ) : Prop :=
  ∀ (D : Disk) (r q P M : ℕ), D.Large (margin r) → 0 < q → f.cell.q ∣ q → 0 < P →
    ∃ N ≥ M, P ∣ q*N ∧ InputVolume f D (q*N) r k

theorem Admissible.input_volumes [Finite G] (h : Admissible e f) : ∃ k, InputVolumes f k := by
  obtain ⟨a,k,s⟩ := id h
  refine ⟨k,fun D r q P M large hq div hp ↦ ?_⟩
  have p : f.cell.q ∣ q*P := dvd_mul_of_dvd_left div P
  obtain ⟨L,⟨pos,sz,dv⟩,fit,_,plane⟩ :=
    h.choose_volume D r (max a (q*M)) (Nat.mul_pos hq hp) p
  obtain ⟨a₀,a₁⟩ := max_le_iff.mp sz
  have phys := (s L ⟨pos,a₀,dvd_trans p dv⟩).1
  have col := dvd_trans (dvd_mul_left P q) dv
  obtain ⟨N,rfl⟩ := dvd_trans (dvd_mul_right q P) dv
  exact ⟨N,Nat.le_of_mul_le_mul_left a₁ hq,col,large,fit,fun g ↦ (phys g).2,plane⟩

omit [Group G] in
theorem Face.InputVolumes.scalar (h : InputVolumes f k) (large : D.Large (margin r))
    (pn : 0 < n) (pd : 0 < d) (div : f.cell.q ∣ 2*n) (a m : ℕ) :
    ∃ N ≥ 2, m ≤ d*N ∧ colorsPeriod n 0 (reach a d) ∣ 2*n*(d*(d*N)) ∧
      InputVolume f D (2*n*(d*(d*N))) r k := by
  obtain ⟨N,hN,y⟩ := h D r (2*n*d*d) (colorsPeriod n 0 (reach a d)) (max 2 m)
    large (by positivity) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div d) d) (Nat.succ_pos _)
  obtain ⟨u,v⟩ := max_le_iff.mp hN
  refine ⟨N,u,v.trans (Nat.le_mul_of_pos_left _ pd),?_⟩
  simpa only [Nat.mul_assoc] using y

theorem Face.scalar_room (B : Type) (K j k n d h : ℕ) :
    ∃ R, ∀ r ≥ R, ScalarRoom B K r j k n d h := by
  let p := Blocking.sectorCost j (scalarArcCost n d h)
  refine ⟨(Bundle.device K (Nat.card B)).dim + (j+(k+1)) +
    (coloringBound (scalarWidth n d h)+1) + 8*p*p,fun r hr ↦ ?_⟩
  refine ⟨by omega,by omega,by omega,?_⟩
  change 8*p*p ≤ margin r
  unfold margin
  omega

end Onsiteability
