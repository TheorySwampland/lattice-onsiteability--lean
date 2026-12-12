import Onsiteability.TextureClass

/-!
# Canceling an image class on the same alphabet

This is the last algebraic test in criterion.md. The statement separates
the equality of classes from any particular choice of group primitives.
-/

noncomputable section
namespace Onsiteability.Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L]

theorem Lifts.sub {d d' : G → Rule L A} {a b a' b' : G → G → Rule L A}
    {c c' : G → G → G → Rule L A} (hd : Lifts d a b c) (hd' : Lifts d' a' b' c') :
    Lifts (fun g ↦ d g - d' g) (fun g h ↦ a g h - a' g h) (fun g h ↦ b g h - b' g h)
      (fun g h k ↦ c g h k - c' g h k) := by
  constructor
  · intro g h
    rw [d₁_sub,hd.1,hd'.1,div,div,div,map_sub,map_sub,sub_add_sub_comm]
  · intro g h k
    obtain ⟨u,v,h₁,h₂⟩ := hd.2 g h k
    obtain ⟨u',v',h₁',h₂'⟩ := hd'.2 g h k
    refine ⟨u-u',v-v',?_,?_⟩
    · rw [d₂_sub,map_sub,sub_add_sub_comm,h₁,h₁',map_sub]
    · rw [d₂_sub,map_sub,sub_sub_sub_comm,h₂,h₂',map_sub]

namespace Texture

variable {B : Type} [Group B] [MulAction B L] {e : Extension G B}
  (s : Section e) (q : L → B) (hq : ∀ g a, q (g • a) = g * q a)
  {χ : B → B → Bit} {d : B → Rule L Angle} {z : B → Angle}
  {a b : B → B → Rule L Angle} {c : B → B → B → Rule L Angle}

omit [MulAction G L] in
include hq in
theorem cancel_iff (he : Central e) (hχ : OddEndpoint.Closed χ) (o : L)
    (hd : Lifts (recenter d z) a b c) :
    StrongTrivial (fun g ↦ d g + density s q χ g) ↔
      ∃ u, ∀ g h k l, strong o c g h k l -
        Additive.ofMul (OddEndpoint.correction s χ g h k l) = d₃ trivial u g h k l := by
  have hh := hd.sub (lifts s q hq he hχ)
  have heq : (fun g ↦ recenter d z g - density s q χ g) =
      recenter (fun g ↦ d g + density s q χ g) z := by
    funext g
    rw [recenter,recenter,sub_eq_add_neg _ (density _ _ _ _),density_self]
    abel
  rw [heq] at hh
  rw [hh.strongTrivial_iff o,hh.strongZero_iff o]
  have h₀ (g h k l : B) :
      strong o (fun i j k ↦ c i j k - lastLift s q χ i j k) g h k l =
      strong o c g h k l - Additive.ofMul (OddEndpoint.correction s χ g h k l) := by
    rw [strong,d₃_sub,map_sub,last_coboundary s q hq he hχ,evaluate_const]
    rfl
  simp only [h₀]

end Texture
end Onsiteability.Density
