import Onsiteability.GradeTrial

/-! # Combining removed interior registers and the exterior representation -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {n t : Site → Region} {A T : Finset Site} {Z : G → U} {Y : B → U}
  {V V' : G →* U} {w a : U} {R S : Region} {L r j k l m : ℕ} {b : Blocking L}
  {f : Family G} {D : Disk} {U₀ : Site → G →* U} {W : Circuit} {I : Arc}
  {P H Q : B → B → U}
open Plaquette Density.Texture
variable {d q : ℕ} {c : B → B → Bits B} {z : G →* U} {x : ℝ}

theorem Blocking.TestFrame.raised (h : b.TestFrame e f U₀ D W r j k)
    (inD : b.inside D = D.sites 0)
    (back : ∀ i ∈ b.inside D, Carries w⁻¹ (b.net f.cell i) (n i))
    (even : IsEven w.val)
    (out : Onsite e ((torus L \ b.inside D).sup (b.net f.cell)) V')
    (prod : ∀ g, act w (Z g) = V g * V' g)
    {u : Restriction B} {i : IntervalChoice B}
    (site : Onsite e (b.bulkReg D (margin r)) z) (cut : u.cut = b.cut D)
    (ag : u.Agrees D (margin r) f s) (bd : u.BoundaryValid D (margin r) f s)
    (fac : i.Factors u D (margin r) I f.cell)
    (disk : raisedLift s (value (cutoff (b.inside D) W)) u.disk z =
      fun g ↦ act w (Y g) * V (lift s g))
    (pair : pairIn (value (cutoff (b.inside D) W)) (i.interval u D (margin r) I) =
      fun g t ↦ act w (P g t) * act w (H g t))
    (dis : Disjoint R S)
    (left : (patch (b.inside D) ((b.cut D).capSites D (bufferNat (margin r)) I.start) (j*j)).sup n ≤ R)
    (right : (patch (b.inside D) ((b.cut D).capSites D (bufferNat (margin r))
      (I.start+I.length)) (j*j)).sup n ≤ S)
    (read : GradeRead (fun g ↦ Y g * Z (lift s g)) (fun g t ↦ P g t * H g t) R d c) :
    GradeTrial s f d c D (margin r) I := by
  have sep : Disjoint (b.inside D) (torus L \ b.inside D) :=
    Finset.disjoint_left.mpr fun _ a m ↦ (Finset.mem_sdiff.mp m).2 a
  have ext := Prod.disjoint_iff.mpr ((b.net_geometric f.cell).separated.on_sets sep)
  have core : D.core (margin r) ⊆ b.inside D := inD.symm ▸ D.core_sub _
  have sum := b.region_split f.cell D _ core
  have split := ext
  rw [sum,disjoint_sup_left] at split
  have comp := onsite_pair site out split.2
  have e := h.cut.local_value
  let a := value (cutoff (b.inside D) W)
  have commute (g : G) : Commute a (V' g) :=
    e.commute (out.1 g) (Prod.disjoint_iff.mp ext)
  refine ⟨u,i,ag,bd,fac,_,_,w⁻¹*a,R,S,?_,comp,(preserves_even even).inv.mul
    (preserves_even e.2),dis,?_,?_,?_⟩
  · rw [cut]
    exact disjoint_sup_right.mpr ⟨b.bulk_disjoint f.cell D _,split.1⟩
  · rw [cut]
    exact h.unpacked_cap back left
  · rw [cut]
    exact h.unpacked_cap back right
  have pi : pairIn (w⁻¹*a) (i.interval u D (margin r) I) = fun g t ↦ P g t * H g t := by
    funext g t
    have ep := congrFun (congrFun pair g) t
    change act a _ = act w (P g t) * act w (H g t) at ep
    rw [pairIn,← act_act,ep,← act_mul,act_act,inv_mul_cancel,one_act]
  rw [pi,split_raised disk prod commute]
  exact read

end Onsiteability
