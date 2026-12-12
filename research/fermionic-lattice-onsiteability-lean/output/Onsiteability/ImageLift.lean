import Onsiteability.ImageTail

/-! # One lift of the same density suffices for the image test -/

noncomputable section
namespace Onsiteability
open Density

variable {G B L : Type} [Group G] [Group B] [MulAction B L] {e : Extension G B} {s : Section e}
  {F : B → Density.Rule L Angle} {z z' : B → Angle}
  {a b a' b' : B → B → Density.Rule L Angle}
  {c c' : B → B → B → Density.Rule L Angle}

theorem InImage.transfer (o : L) (l : Lifts (recenter F z) a b c)
    (m : Lifts (recenter F z') a' b' c') (h : InImage s (strong o c)) :
    InImage s (strong o c') := by
  obtain ⟨χ,v,u,k⟩ := h
  obtain ⟨x,t,j⟩ := l.change o (l.correction o m)
  have y : (fun g h k ↦ c' g h k - c g h k) =
      fun g h k ↦ d₂ pull x g h k + const L (t g h k) :=
    funext fun g ↦ funext fun h ↦ funext (j g h)
  refine ⟨χ,v,fun i j w ↦ t i j w + u i j w,fun g h i j ↦ ?_⟩
  have r := congrArg (fun p ↦ d₃ pull p g h i j) y
  rw [d₃_sub,d₃_add,d₃_d₂ pull mul_pull,zero_add,d₃_const] at r
  have m : strong o c' g h i j - strong o c g h i j = d₃ Density.trivial t g h i j := by
    rw [strong,strong,← map_sub,r,evaluate_const]
  rw [d₃_add,← m,← k]
  abel

theorem InImage.lift_iff (o : L) (l : Lifts (recenter F z) a b c)
    (m : Lifts (recenter F z') a' b' c') :
    InImage s (strong o c) ↔ InImage s (strong o c') :=
  ⟨InImage.transfer o l m,InImage.transfer o m l⟩

namespace Face
open Density.Texture

variable {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable [Fintype B] {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B}
  {u t : Bits B} {F₀ : B → Density.Rule (Grid d → B) Angle}

theorem DensityTail.single (tail : DensityTail s S q b C V α u t d F₀)
    (h : Admissible e f) (he : Central e) (hq : RegularCopy e q) (col : HasColumns s q)
    (hD : 0 < D) (size : vertexSize b r j m ≤ n) (erase : Erases V d u t)
    (o : Grid d → B) {z : B → Angle}
    {a₁ a₂ : B → B → Density.Rule (Grid d → B) Angle}
    {c₀ : B → B → B → Density.Rule (Grid d → B) Angle}
    (l : Lifts (recenter F₀ z) a₁ a₂ c₀) (im : InImage s (strong o c₀)) :
    StablyOnsite e f :=
  tail.stable h he hq col hD size erase o (fun _ _ _ _ m ↦ im.transfer o l m)

end Face
end Onsiteability
