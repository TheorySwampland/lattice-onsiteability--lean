import Onsiteability.BeltCost

/-! # Realization of a rim residual after exact right division by the graded edge words -/

noncomputable section
namespace Onsiteability.Face
open Cut
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {R : Region} {p : Resolution R I}
  {K : J → Region} {D : Disk} {A : Arc} {d : Cut} {s : CircleNet} {n : Site → Region}
  {L r m j k : ℕ} {a b t e w : ℝ} {u v z : U}
open Density.Texture Plaquette
variable {B : Type} [Group B] [Fintype B] {Z U₀ U₁ : B → U}
  {aux : Site → Region} {P : Resolution ((torus L).sup aux) (torus L → B)}
  {ζ β i q h : ℕ} {y : J → Site}

structure BeltRoom (d : Cut) (D : Disk) (A : Arc) (t : ℝ) (r j k h ζ β m i : ℕ) : Prop where
  inside : d.inside = D.sites 0
  large : D.Large i
  lo : 0 ≤ t
  hi : t ≤ A.length
  end_le : A.length ≤ D.circumference
  belt : (d.belt D m).Nonempty
  square : j*j ≤ r
  edge : k ≤ r
  aperture : rimRoom j k h ≤ r
  inner : 2*rimRoom j k h ≤ ζ
  outer : β+2*rimRoom j k h ≤ m
  depth : rimDepth j k h ≤ r
  split : 8*rimDepth j k h*rimDepth j k h ≤ m
  expand : m+8*((k+k)*(k+k)) ≤ i

def rimCost (j k h : ℕ) := joinCost (rimDepth j k h) k

theorem belt_implementation (b₀ : BeltRoom d D A t r j k h ζ β m i)
    (fit : FitsDisk D L r) (pos : 0 < L)
    (col : 2*h+1 ∣ L) (per : 2*rimRange j k+1 ∣ L)
    (array : LabelArray n aux (torus L) P) (chart : BlockChart K n L h y)
    (stat : ∀ g, Mobile n (torus L) L 0 (Z g))
    (law : ∀ g k, residueDefect Z U₁ g k = 1)
    (agree : ∀ g, AgreesOn (U₀ g) (U₁ g) ((D.core q).sup n))
    (impl : ∀ g, Implemented n (D.core ζ) L j (U₀ g)) (e : β = defectReach q (j*j))
    {Q F H : U} (mq : Implemented n (rimSet D ζ β) L k Q)
    (mf : Implemented n (rimSet D ζ β) L k F) (mh : Implemented n (rimSet D ζ β) L k H)
    {g l : B} (zero : Profile P K (residueDefect Z U₀ g l * (Q*(F*H))⁻¹) 0) :
    NeutralOn P K n (d.belt D m) 0 (rimDepth j k h)
      (residueDefect Z U₀ g l * (Q*(F*H))⁻¹) := by
  have s := array.geo.separated
  have m₀ := fun g ↦ (impl g).mobile ((D.core_sub _).trans fit.subset) s
  have reach := rim_spread s ((rim_subset ..).trans fit.subset) stat m₀ mq mf mh g l
  have loc := rim_local fit b₀.square stat m₀ law agree impl e mq mf mh g l
  have a₀ := zero.neutral array chart pos col per loc ((rim_subset ..).trans fit.subset)
    reach.forward b₀.belt (rim_enlarge fit b₀.inside b₀.aperture b₀.inner b₀.outer)
  exact a₀.unroll (Finset.inter_subset_left.trans
    (show d.inside ⊆ D.sites 0 from b₀.inside.subset)) fit b₀.depth

end Onsiteability.Face
