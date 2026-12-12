import Onsiteability.ScalarDisk

/-! # The exact three-sector factorization and the chosen endpoint operators -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {R T : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {V : G →* U} {A : B → U} {u : U} {f : Config L → Angle}
variable {d : ℕ} {M : Finset Point} {v : B → Density.Rule L Angle}
  {a b : B → B → Density.Rule L Angle} {c : B → B → B → Density.Rule L Angle}

def southeast (i : Point) : Bool := rightHalf i && decide (i.2 ≤ 0)
def northeast (i : Point) : Bool := rightHalf i && decide (0 < i.2)
def westHalf (i : Point) : Bool := !rightHalf i

def lowGate (p : Resolution R I) (x : I → Config L) (d : ℕ) (l : ℤ)
    (c : B → B → B → Density.Rule L Angle) (g h k : B) :=
  readGate p x (fun y ↦ -endpoint d (pole l) c g h k y)

def highGate (p : Resolution R I) (x : I → Config L) (d : ℕ) (h : ℤ)
    (c : B → B → B → Density.Rule L Angle) (g i k : B) :=
  readGate p x (endpoint d (pole h) c g i k)

theorem sector_sum {J K H : Mask}
    (r : ∀ i, J i = (K i || H i)) (u : ∀ i, K i = true → H i = false)
    (M : Finset Point) (d : ℕ) (a b : B → B → Density.Rule L Angle)
    (g k : B) (y : Config L) :
    sectorAngle M d a b J g k y =
      sectorAngle M d a b K g k y + sectorAngle M d a b H g k y := by
  simp only [sectorAngle,arcSum,flux_rim]
  rw [rim_split M J K H r u,rim_split M J K H r u]
  abel

theorem sector_mul {J K H : Mask}
    (r : ∀ i, J i = (K i || H i)) (u : ∀ i, K i = true → H i = false)
    (p : Resolution R I) (x : I → Config L) (M : Finset Point) (d : ℕ)
    (a b : B → B → Density.Rule L Angle) (g k : B) :
    sectorGate p x M d a b J g k =
      sectorGate p x M d a b K g k * sectorGate p x M d a b H g k := by
  unfold sectorGate
  rw [funext (sector_sum r u M d a b g k)]
  exact ((read_values p x _).mul (read_values p x _)).gate.symm

theorem arc_mul (p : Resolution R I) (x : I → Config L) (M : Finset Point) (d : ℕ)
    (a b : B → B → Density.Rule L Angle) (g k : B) :
    sectorGate p x M d a b rightHalf g k =
      sectorGate p x M d a b southeast g k * sectorGate p x M d a b northeast g k := by
  apply sector_mul
  · intro i
    rcases le_or_gt i.2 0 with h|h
    · simp [southeast,northeast,h,not_lt.mpr h]
    simp [southeast,northeast,h,not_le.mpr h]
  intro i m
  have w := of_decide_eq_true (Bool.and_eq_true_iff.mp m).2
  simp [northeast,not_lt.mpr w]

theorem scalar_sectors (hy : Onsite e T V) (l : R ≤ T)
    (z : Shifts p x (V ∘ lift s)) (h : Density.BlockLift d v a b c)
    (M : Finset Point) (g k : B) :
    defect s (regionParity T) (scalarDisk p x s V M d v) g k =
      sectorGate p x M d a b westHalf g k *
        (sectorGate p x M d a b southeast g k * sectorGate p x M d a b northeast g k) := by
  rw [scalarDisk_defect hy l z h,← arc_mul]
  apply sector_mul <;> intro i <;> cases t : rightHalf i <;> simp [westHalf,t]

theorem scalar_read {l : ℤ} {n : ℕ}
    (q : Spans M l n) (z : Shifts p x (V ∘ lift s))
    (d : ℕ) (v : B → Density.Rule L Angle) (a b : B → B → Density.Rule L Angle)
    (c : B → B → B → Density.Rule L Angle) :
    ScalarRead (scalarDisk p x s V M d v)
      (fun g k ↦ sectorGate p x M d a b southeast g k * sectorGate p x M d a b northeast g k)
      (sectorGate p x M d a b southeast) (lowGate p x d l c) (highGate p x d (l+n) c) d a b c := by
  refine ⟨M,l,n,q,R,I,inferInstance,p,x,scalarDisk_shifts z M d v,fun g k ↦ ?_,
    fun _ _ ↦ (read_values p x _).diagonal,fun _ _ _ ↦ ⟨read_values p x _,read_values p x _⟩⟩
  dsimp only
  rw [← arc_mul]
  exact read_values p x _

end Onsiteability.Plaquette
