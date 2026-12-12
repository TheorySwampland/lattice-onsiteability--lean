import Onsiteability.LayerComparison

/-! # A local, phase-exact reset variation for the full four-part program -/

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

theorem layers (A B C D a b c d : U) :
    A * (B * (C * (D * 1 * d⁻¹) * c⁻¹) * b⁻¹) * a⁻¹ =
      A*B*C*D * (a*b*c*d)⁻¹ := by group

theorem Patch.compare (p : Patch f.cell D n a (a+d+19) i o w x x' y y')
    (size : vertexSize b r j m ≤ n) (law : H.Law α) (hq : RegularCopy e q)
    (bnd : Bounds a u t) (erase : Erases H.rule d u t)
    (p₀ : P.Uses H.rule α) (p₁ : L.Uses H.rule α) :
    PairAt (balanced f.cell D B) (2*n*d) (a+d+25) i o w
      (variation (P.explicitControl H.rule u t) (board x) (board x'))
      (variation (L.explicitControl H.rule u t) (board y) (board y')) := by
  have start : PairAt (balanced f.cell D B) (2*n*d) (a+d+1) i o w 1 1 :=
    ⟨LocalEven.one _,LocalEven.one _,act_one _⟩
  have k := start.block (p.shrink le_rfl (by omega)) P L size law hq bnd erase p₀ p₁
  have u₁ := k.word (pn := pn) (p.shrink (by omega) (by omega)) bnd
  have u₂ := u₁.edge (p.shrink (by omega) (by omega)) P L size
  have u₃ := u₂.face p P L
  rw [layers,layers] at u₃
  exact u₃

theorem Patch.linked (p : Patch f.cell D n a (a+d+19) i o w x x' y y')
    (size : vertexSize b r j m ≤ n) (law : H.Law α) (hq : RegularCopy e q)
    (bnd : Bounds a u t) (erase : Erases H.rule d u t)
    (p₀ : P.Uses H.rule α) (p₁ : L.Uses H.rule α) (g : B)
    (inter : Interlaces w (P.A (lift s g)) (L.A (lift s g))
      (region (balanced f.cell D B) (2*n*d) (a+d+25) i)) :
    Linked P.A L.A s (P.explicitControl H.rule u t) (L.explicitControl H.rule u t)
      g (board x) (board x') (board y) (board y') := by
  have k := p.compare size law hq bnd erase p₀ p₁
  have l := ((p.smul g).compare size law hq bnd erase p₀ p₁).2.2
  rw [board_smul,board_smul,board_smul,board_smul] at l
  exact ⟨w,_,k.1.1,inter,k.2.2,l⟩

end Onsiteability.Face.Reset
