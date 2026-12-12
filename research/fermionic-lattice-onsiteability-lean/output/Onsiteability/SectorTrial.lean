import Onsiteability.RaisedTrial

/-! # Transport of the three circuits to one actual degree measurement -/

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

theorem Cut.Sectors.pack {b₀ : Cut} (a : b₀.Sectors D I x n m q P H Q)
    (e : IsEven w.val) (h : ∀ i ∈ b₀.inside, Carries w (n i) (t i)) :
    b₀.Sectors D I x t m q (pairIn w P) (pairIn w H) (pairIn w Q) := by
  intro g k
  obtain ⟨p,s,r⟩ := a g k
  exact ⟨p.recode e (fun i hi ↦ h i (Finset.mem_inter.mp hi).1),
    s.recode e (fun i hi ↦ h i (Finset.mem_inter.mp hi).1),
    r.recode e (fun i hi ↦ h i (Finset.mem_inter.mp hi).1)⟩

theorem Blocking.TestFrame.grade (h : b.TestFrame e f U₀ D W r j k)
    (inD : b.inside D = D.sites 0)
    (back : ∀ i ∈ b.inside D, Carries w⁻¹ (b.net f.cell i) (n i))
    (even : IsEven w.val)
    (out : Onsite e ((torus L \ b.inside D).sup (b.net f.cell)) V')
    (prod : ∀ g, act w (Z g) = V g * V' g)
    (fwd : ∀ i ∈ b.inside D, Carries w (n i) (b.net f.cell i))
    (site : Onsite e ((b.inside D).sup (b.net f.cell)) V)
    (impl : ∀ g, Implemented (b.net f.cell) (b.inside D) 0 1 (V g))
    (ag : ∀ g, AgreesOn (V g) (act w (Z g)) ((b.inside D).sup (b.net f.cell)))
    (disk : ∀ g, Implemented n (b.inside D) 0 l (Y g))
    (core : b.CoreAction s f U₀ D W r j (fun g ↦ act w (Y g) * V (lift s g)))
    (long : D.Long (margin r) I) (lo : buffer (margin r) ≤ x)
    (up : x+buffer (margin r) ≤ I.length) (size : l+1 ≤ r) (hm : m+8*(j*j) ≤ margin r)
    (hn : 8*Blocking.sectorCost j q*Blocking.sectorCost j q ≤ margin r)
    (pieces : (b.cut D).Sectors D I x n m q P H Q)
    (law : ∀ g h, Face.residueDefect (Z ∘ lift s) Y g h = Q g h * (P g h * H g h))
    (dis : Disjoint R S)
    (left : (patch (b.inside D) ((b.cut D).capSites D (bufferNat (margin r)) I.start) (j*j)).sup n ≤ R)
    (right : (patch (b.inside D) ((b.cut D).capSites D (bufferNat (margin r))
      (I.start+I.length)) (j*j)).sup n ≤ S)
    (read : GradeRead (fun g ↦ Y g * Z (lift s g)) (fun g t ↦ P g t * H g t) R d c) :
    GradeTrial s f d c D (margin r) I := by
  have packed (g : B) := (disk g).recode even fwd
  have imp (g : B) := (packed g).mul (impl (lift s g))
  have eq (g h : B) :
      defect s (regionParity ((b.inside D).sup (b.net f.cell)))
        (fun g ↦ act w (Y g) * V (lift s g)) g h =
        pairIn w Q g h * (pairIn w P g h * pairIn w H g h) := by
    rw [Face.packed_defect site ag (fun g ↦ (packed g).localEven),law,act_mul,act_mul]
    rfl
  obtain ⟨Z₀,u,i,z,cut,a,b₀,f₀,_,di,pa,_⟩ := sector_reading h.large h.fit h.bounded h.aux
    h.phys h.plane h.basis h.room imp size core long lo up hm hn
    (pieces.pack even fwd) eq (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
  exact h.raised inD back even out prod z cut a b₀ f₀ di pa dis left right read

end Onsiteability
