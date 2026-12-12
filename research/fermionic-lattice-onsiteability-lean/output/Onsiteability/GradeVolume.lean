import Onsiteability.PackedGrade

/-! # A cofinal size compatible with both reset schedules and all controlled gates -/

noncomputable section
namespace Onsiteability.Face
open Plaquette.Round
variable {G : Type} [Group G] {f : Family G} {D : Disk} {n a d i j p b k r m q l : ℕ}

theorem common_period (n a d i : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ L, P ∣ L → GradePeriod n a d i L := by
  let x := colorsPeriod n 0 1
  let y := colorsPeriod n 0 (reach a d)
  let z := 2*(2*n*d)+1
  let t := 2*balanceReach n a d i+1
  let u := 2*rimRange (diskCost n a d i) (wordCost n a d)+1
  refine ⟨x*(y*(z*(t*u))),by unfold x y z t u colorsPeriod; positivity,fun L h ↦ ?_⟩
  have f : y*(z*(t*u)) ∣ L := dvd_trans (dvd_mul_left _ _) h
  have g : z*(t*u) ∣ L := dvd_trans (dvd_mul_left _ _) f
  have k : t*u ∣ L := dvd_trans (dvd_mul_left _ _) g
  exact ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_right _ _) f,
    dvd_trans (dvd_mul_right _ _) g,dvd_trans (dvd_mul_right _ _) k,dvd_trans (dvd_mul_left _ _) k⟩

omit [Group G] in
theorem InputVolumes.grade (h : InputVolumes f k) (large : D.Large (margin r))
    (pn : 0 < n) (pd : 0 < d) (div : f.cell.q ∣ 2*n) (a i l m : ℕ) :
    ∃ N, 2*(l+1+1) < N ∧ m ≤ d*N ∧ GradePeriod n a d i (2*n*(d*N)) ∧
      InputVolume f D (2*n*(d*N)) r k := by
  obtain ⟨P,pos,per⟩ := common_period n a d i
  obtain ⟨N,hN,y,z⟩ := h D r (2*n*d) P (max (2*(l+1+1)+1) m)
    large (by positivity) (dvd_mul_of_dvd_left div d) pos
  obtain ⟨u,v⟩ := max_le_iff.mp hN
  rw [Nat.mul_assoc (2*n) d N] at y z
  exact ⟨N,u,v.trans (Nat.le_mul_of_pos_left _ pd),per _ y,z⟩

theorem grade_room (B : Type) (K j k l m q b : ℕ) :
    ∃ R, ∀ r ≥ R, GradeRoom B K r j k l m q b := by
  refine ⟨(Bundle.device K (Nat.card B)).dim + (j+(k+1)) + (l+1) + (m+8*(j*j)) +
    (8*Blocking.sectorCost j q*Blocking.sectorCost j q) + (b+2*(j*j)),fun r hr ↦ ?_⟩
  have : r ≤ margin r := by unfold margin; omega
  constructor <;> omega

end Onsiteability.Face
