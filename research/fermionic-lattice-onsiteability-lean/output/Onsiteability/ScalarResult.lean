import Onsiteability.RoundLayout

/-! # Physical scalar disks for every extracted density after parity erasure -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N K j r k m n b a h l i : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
  {S : Mesh s f K j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
  {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B}
  {u t : Bits B} [Fintype B]
  {F : B → Density.Rule (Grid d → B) Angle} {z : B → Angle}
  {A E : B → B → Density.Rule (Grid d → B) Angle}
  {c : B → B → B → Density.Rule (Grid d → B) Angle}
  {D : Disk} {J : Arc}
variable [Finite G] {H : Setup S q b C M}

theorem DensityTail.scalar_disks (p : DensityTail s S q b C V α u t d F)
    (he : Central e) (hf : Admissible e f) (hq : RegularCopy e q) (hk : 0 < K)
    (size : vertexSize b r j m ≤ n) (erase : Erases V d u t)
    (step : Density.BlockLift d (recenter F z) A E c) :
    ScalarDisks s f d A E c :=
  p.round he hf hq hk size erase step (Plaquette.Round.trials pn (NeZero.pos d))

namespace Setup.InstalledTail

theorem after_erasure (p : H.InstalledTail α) (hf : Admissible e f)
    (he : Central e) (w : Vanishing s f)
    (card : d = Nat.card B) (erase : Erases H.rule d u t)
    (den : DensityTail s S q b C H.rule α u t d F)
    (lifted : Lifts (recenter F z) A E c) :
    InImage s (strong 1 c) := by
  obtain ⟨x,y,r⟩ := lifted.clear 1
  rw [← card] at r
  exact w.raised_scalar he hf r lifted 1
    (den.scalar_disks he hf p.1 p.2.2.1 p.2.2.2.2.1 erase r)

theorem sufficient_of_grade (p : H.InstalledTail α) (hf : Admissible e f)
    (he : Central e) (w : Vanishing s f)
    (grade : let d := Nat.card B
             ∀ x y c, Degree.Lifts (inputBits H.rule) x y c →
               ∀ u t, Degree.BlockLift d (inputBits H.rule) u t c →
                 GradeDisks s f d c) :
    StablyOnsite e f := by
  refine p.sufficient_of_lifted hf he w grade ?_
  intro d _ u t e F L Z x y c _ u' t' h
  exact L.scalar_disks he hf p.1 p.2.2.1 p.2.2.2.2.1 e h

theorem sufficient_of_third (p : H.InstalledTail α) (hf : Admissible e f)
    (he : Central e) (w : Vanishing s f)
    (grade : ∃ a b c, Degree.Lifts (inputBits H.rule) a b c ∧ Degree.StrongZero c) :
    StablyOnsite e f := by
  refine p.sufficient hf he grade (fun _ _ e ↦ p.reset_local hf e) ?_
  intro d i u t erase F den
  obtain ⟨z,a,b,c,l⟩ := den.laws.lifts 1
  exact ⟨z,a,b,c,l,p.after_erasure hf he w rfl erase den l⟩

end Setup.InstalledTail

end Onsiteability.Face
