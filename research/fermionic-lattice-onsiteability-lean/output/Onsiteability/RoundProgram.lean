import Onsiteability.GradeScale

/-! # Disk and three exact sector circuits from the full graded action -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette
open Onsiteability.Texture (Square Edge Edges rep reduce)
open scoped Classical
variable {B : Type} [Group B] [Fintype B]
  {N n d D b r j m a : ℕ} [NeZero N] [NeZero d] {c : Cell}
  {net aux : Site → Region} {K : Square N → Region} {f : Square N → Address}
  {P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B)}
variable {p : PhysicalPanel P K net a f} {u t : B → Bits B} {c₀ : B → B → Bits B}
  {v : 0 < 2*n*(d*N)} {l : ℕ} {M : Mask}
variable {Z : B → U} {U₀ : B → U} {e₀ : B → Bits B}
variable {D₀ : Disk} {q τ ζ ρ k : ℕ} {A S : Finset Site} {V : U} {g : B}
  {y : Square N → Site}
open Cut
variable {A₀ : Arc} {d₀ : Cut} {b₀ : ℝ} {β i : ℕ} {U₁ : B → U}
open Plaquette.Round
variable {s₀ : GradeScale}

def rimPrice (n a d k : ℕ) := rimCost (diskCost n a d k) (wordCost n a d) (2*n*d)

structure GradePeriod (n a d k L : ℕ) : Prop where
  control : colorsPeriod n 0 1 ∣ L
  pairs : colorsPeriod n 0 (reach a d) ∣ L
  sites : 2*(2*n*d)+1 ∣ L
  initial : 2*balanceReach n a d k+1 ∣ L
  final : 2*rimRange (diskCost n a d k) (wordCost n a d)+1 ∣ L

omit [NeZero d] in
theorem Wired.round_program (wire : Wired p) (rad : GradeRange a u t c₀)
    (step : Degree.BlockLift d e₀ u t c₀) (hp : 0 < 2*n*d)
    (ch : BlockChart K net (2*n*(d*N)) (2*n*d) y)
    (big : 2*(l+1+1) < N) (eq : D₀ = disk (2*n*d) l s₀.slack)
    (inside : d₀.inside = D₀.sites 0) (fit : FitsDisk D₀ (2*n*(d*N)) ρ)
    (large : D₀.Large (margin ρ))
    (size : s₀.Sized (diskCost n a d k) (wordCost n a d) (2*n*d) (gradeWidth n a d))
    (allows : s₀.Allows (diskCost n a d k) (wordCost n a d) (2*n*d) ρ)
    (per : GradePeriod n a d k (2*n*(d*N)))
    (stat : ∀ g, Mobile net (torus (2*n*(d*N))) (2*n*(d*N)) 0 (Z g))
    (mov : ∀ g x, conjugate (Z g) (P.P (g⁻¹ • x)) = P.P x)
    (norm : ∀ g i, Normalizes (Z g) (K i))
    (law : ∀ g h, residueDefect Z U₁ g h = 1)
    (motion : ∀ g, Mobile net (torus (2*n*(d*N))) (2*n*(d*N)) k (U₁ g))
    (grade : ∀ g, Profile P K (U₁ g) (fullBits n d N v u t g))
    (c : Cell) :
    ∃ (Y : B → U) (F H Q : B → B → U),
      (∀ g, Implemented net (D₀.sites 0) 0 (diskCost n a d k) (Y g)) ∧
      (∀ g, AgreesOn (Y g) (U₁ g) ((D₀.core (margin s₀.crop)).sup net)) ∧
      (∀ g, Profile P K (Y g) (zoneBits v l u t g)) ∧
      d₀.Sectors D₀ (eastArc D₀) (quarter D₀) net s₀.endWidth (rimPrice n a d k) F H Q ∧
      (∀ g h, residueDefect Z Y g h = Q g h * (F g h * H g h)) ∧
      ∀ g h, Profile P K (F g h * H g h) (arcBits v l Plaquette.east c₀ g h) := by
  subst D₀
  have sp := size.rooms allows rfl inside large
  have w := size.sector_le.trans ((Nat.le_add_right ..).trans size.belt_le)
  have mb := (Nat.le_add_right ..).trans size.grow
  have pl := wire.placement hp inside rfl (sp.large.lower mb) fit size.width size.sector_le w c
  have program (g : B) := wire.residual_program rad ch per.sites per.initial (motion g) (grade g)
  let D := disk (2*n*d) l s₀.slack
  choose Y impl pr agree using fun g ↦ wire.crop rad big (fit.down allows.crop) size.crop_room
    size.pad_room (D.core_anti size.inset_le) (D.core_sub _)
    (wire.coverage hp big) (wire.inside hp size.width fit) (program g)
  obtain ⟨F,H,Q,y,z,o⟩ := wired_sectors wire rad step ch big fit sp pl per.sites per.final
    stat mov norm law agree impl size.depth_eq pr c
  have dj := size.crop_room.trans allows.crop
  exact ⟨Y,F,H,Q,fun g ↦ ((impl g).unroll (D.core_sub _) fit dj).on_set (D.core_sub _),
    agree,pr,y,z,o⟩

end Onsiteability.Face
