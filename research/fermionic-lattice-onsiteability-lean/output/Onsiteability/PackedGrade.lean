import Onsiteability.PackedCore

/-! # Realizing the graded measurement on a single bundled device -/

noncomputable section
namespace Onsiteability.Face
open Cut Density.Texture Plaquette
open scoped Classical
variable {G B J : Type} [Group G] [Group B] [Fintype B] [Fintype J]
  {e : Extension G B} {s : Section e} {f : Family G} {D : Disk} {I : Arc}
  {d K L r j k m q l b : ℕ} {W : Circuit} {p : Letters e L J} {X Z : G → U}
  {Y : B → U} {P H Q : B → B → U} {c : B → B → Bits B} {R S : Region} {x : ℝ}

structure GradeRoom (B : Type) (K r j k l m q b : ℕ) : Prop where
  dim : (Bundle.device K (Nat.card B)).dim ≤ r
  sum : j+(k+1) ≤ r
  size : l+1 ≤ r
  cap : m+8*(j*j) ≤ margin r
  arc : 8*Blocking.sectorCost j q*Blocking.sectorCost j q ≤ margin r
  core : b+2*(j*j) ≤ margin r

theorem InputVolume.grade_trial (i : InputVolume f D L r k)
    (room : GradeRoom B K r j k l m q b) (hk : 0 < K)
    (prod : Products e f K L (fun g ↦ X g * p.action g) (fun g ↦ Z g * p.action g))
    (ht : ∀ g, LocalEven ((torus L).sup (balanced f.cell K B)) (Z g))
    (hw : ValidCircuit (recorded f.cell K B) (torus L) L j W)
    (stat : ∀ g, Mobile (recorded f.cell K B) (torus L) L 0
      (Z (lift s g) * p.action (lift s g)))
    (disk : ∀ g, Implemented (recorded f.cell K B) (D.sites 0) 0 l (Y g))
    (rel : ∀ g, AgreesOn (Y g) ((value W)⁻¹ * (X (lift s g) * p.action (lift s g)) *
      value W * (Z (lift s g) * p.action (lift s g))⁻¹) ((D.core b).sup (recorded f.cell K B)))
    (long : D.Long (margin r) I) (lo : buffer (margin r) ≤ x)
    (up : x+buffer (margin r) ≤ I.length)
    (pieces : ((bundled L K B).cut D).Sectors D I x (recorded f.cell K B) m q P H Q)
    (law : ∀ g h, residueDefect (fun g ↦ Z (lift s g) * p.action (lift s g)) Y g h =
      Q g h * (P g h * H g h))
    (dis : Disjoint R S)
    (left : (patch ((bundled L K B).inside D) (((bundled L K B).cut D).capSites D
      (bufferNat (margin r)) I.start) (j*j)).sup (recorded f.cell K B) ≤ R)
    (right : (patch ((bundled L K B).inside D) (((bundled L K B).cut D).capSites D
      (bufferNat (margin r)) (I.start+I.length)) (j*j)).sup (recorded f.cell K B) ≤ S)
    (read : GradeRead (fun g ↦ Y g * (Z (lift s g) * p.action (lift s g)))
      (fun g t ↦ P g t * H g t) R d c) :
    GradeTrial s f d c D (margin r) I := by
  let B₀ := bundled L K B
  have eq := bundled_inside i.fit K B
  have sub : B₀.inside D ⊆ torus L := (B₀.inside_subset D).trans i.fit.subset
  obtain ⟨w,pack⟩ := packing f.cell L B hk
  obtain ⟨u,v,l₀,aux,_,reg,inp⟩ := pack.products prod (fun g ↦ (i.valid g).local_value) ht
  obtain ⟨V,V',site,out,impl,ag,pr⟩ := reg.split sub
  have frame : B₀.TestFrame e f u D (recodeCircuit w (adjCircuit W)) r j k :=
    ⟨i.large,i.fit,Bundle.bounded _ _ _ room.dim,fun x hx ↦ (aux x hx).1,i.valid,i.plane,
      pack.change hw.adj,room.sum⟩
  have back (x) (hx : x ∈ B₀.inside D) := (pack.full x (sub hx)).2.2.1
  have core := Blocking.packed_core (s := s) (Z := fun g ↦ Z g * p.action g)
    i.fit back inp ag stat room.core rel
  refine frame.grade (Z := fun g ↦ Z g * p.action g) eq back pack.even out pr
    (fun x hx ↦ (pack.full x (sub hx)).2.1) site impl ag ?_ core long lo up room.size
    room.cap room.arc pieces law dis left right read
  rw [show B₀.inside D = _ from eq]
  exact disk

end Onsiteability.Face
