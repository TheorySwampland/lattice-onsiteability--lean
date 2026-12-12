import Onsiteability.PairedLast

/-! # The common input patch for a pair of relative controlled products -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Density.Texture
open Onsiteability.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}
variable {L : Setup S q b C (d*N)} [NeZero N] {z : Grid (d*N) → B}
variable {K : ℕ} [NeZero K] {P : Setup S q b C (d*K)} {i : Square K} {o : Square N}
  {x : Square K → Grid d → B} {y : Square N → Grid d → B} {w : U}
  {H : Setup S q b C M} {l : ℕ}
variable {x' : Square K → Grid d → B} {y' : Square N → Grid d → B} {A T : U}

structure Patch (c : Cell) (D n a l : ℕ) (i : Square K) (o : Square N) (w : U)
    (x x' : Square K → Grid d → B) (y y' : Square N → Grid d → B) : Prop where
  bound : a+d+1 ≤ l
  left : 2*(l+4) < K
  right : 2*(l+4) < N
  pair : Cells c D B n d i o (l+4) w
  same : MatchAt (l+4+(a+d+1)) i x o y
  other : MatchAt (l+4+(a+d+1)) i x' o y'
  here : SingleChange i x x'
  there : SingleChange o y y'

namespace Patch
variable {c : Cell} (p : Patch c D n a l i o w x x' y y')
include p

omit [NeZero d] [Group B] in
theorem shrink {b : ℕ} (z : a+d+1 ≤ b) (q : b ≤ l) :
    Patch c D n a b i o w x x' y y' :=
  ⟨z,by have := p.left; omega,by have := p.right; omega,p.pair.shrink (by omega),
    p.same.shrink (by omega),p.other.shrink (by omega),p.here,p.there⟩

omit [NeZero d] in
theorem smul (g : B) : Patch c D n a l i o w (g • x) (g • x') (g • y) (g • y') :=
  ⟨p.bound,p.left,p.right,p.pair,p.same.smul g,p.other.smul g,p.here.smul g,p.there.smul g⟩

omit [NeZero d] [Group B] in
theorem before : 2*(l+3) < K := by have := p.left; omega

omit [NeZero d] [Group B] in
theorem after : 2*(l+3) < N := by have := p.right; omega

omit [NeZero d] [Group B] in
theorem tiles : Cells c D B n d i o (l+3) w := p.pair.shrink (by omega)

omit [NeZero d] [Group B] in
theorem input : MatchAt (l+3+(a+d+1)) i x o y := p.same.shrink (by omega)

omit [NeZero d] [Group B] in
theorem output : MatchAt (l+3+(a+d+1)) i x' o y' := p.other.shrink (by omega)

omit [NeZero d] [Group B] in
theorem far : a+d+1 ≤ l+3 := p.bound.trans (Nat.le_add_right ..)

end Patch
end Onsiteability.Face.Reset
