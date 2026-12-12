import Onsiteability.DiskFrame

/-! # Realizing a single scalar test with the prescribed half-interval -/

noncomputable section
namespace Onsiteability
open Density Plaquette

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {f : Family G} {V : G →* U}
  {N j k r m q d a₀ h₀ z₀ : ℕ} {b : Blocking N} {D : Disk} {A : Arc} {t : ℝ}
  {U₀ : Site → G →* U} {W : Circuit}
  {R : Region} {p : Resolution R I} {x : I → Config L}
  {M : Finset Point} {l : ℤ} {n : ℕ} {v : B → Density.Rule L Angle}
  {a y : B → B → Density.Rule L Angle} {c : B → B → B → Density.Rule L Angle}

theorem Blocking.TestFrame.scalar (h : b.TestFrame e f U₀ D W r j k)
    (lifted : Density.BlockLift d v a y c) (radius : ScalarRange d h₀ v a y c)
    (hq : 0 < q) (hd : 0 < d)
    (plan : Layout D (b.cut D) A t M l n q d a₀ h₀ m)
    (read : ReadsInside p x (b.net f.cell) (b.inside D) q a₀)
    (site : Onsite e ((b.inside D).sup (b.net f.cell)) V)
    (reg : R ≤ (b.inside D).sup (b.net f.cell)) (mov : Shifts p x (V ∘ lift s))
    (ref : ∀ g, Implemented (b.net f.cell) (b.inside D) 0 z₀ (V g))
    (core : b.CoreAction s f U₀ D W r j (scalarDisk p x s V M d v))
    (hi : D.Long (margin r) A) (lo : buffer (margin r) ≤ t)
    (up : t+buffer (margin r) ≤ A.length)
    (size : coloringBound (a₀+q*h₀)+z₀ ≤ r) (hm : m+8*(j*j) ≤ margin r)
    (hn : 8*sectorCost j (arcCost q a₀ h₀)*sectorCost j (arcCost q a₀ h₀) ≤ margin r) :
    ScalarTrial s f d a y c D (margin r) A := by
  obtain ⟨Z,u,i,z,cut,ag,bd,fac,_,disk,intv,part,_,left,right⟩ :=
    sector_reading h.large h.fit h.bounded h.aux h.phys h.plane h.basis h.room
      (plan.disk radius read s hq hd ref) size core hi lo up hm hn
      (plan.sectors radius read hq hd) (scalar_sectors site reg mov lifted M)
      (lowGate p x d l c) (highGate p x d (l+n) c)
  refine ⟨u,i,ag,bd,fac,b.bulkReg D (margin r),Z,value (cutoff (b.inside D) W),?_,z,?_,?_⟩
  · rw [cut]
    exact b.bulk_disjoint f.cell D _
  · intro g j k
    rw [cut,left,right]
    have t₀ := plan.ends radius read g j k
    exact ⟨h.cap hm t₀.1,h.cap hm t₀.2⟩
  rw [disk,intv,part,left,right,triple_back,triple_back]
  exact scalar_read plan.span mov d v a y c

end Onsiteability
