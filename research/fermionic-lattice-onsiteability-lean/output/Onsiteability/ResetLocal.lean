import Onsiteability.InputPatch

/-!
# A common reset comparison for the entire physical program

All labels, gates, phases and both stabilized actions belong to the
given installation. Both sizes need only exceed a fixed bound.
-/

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


def labelRadius (a d : ℕ) := 2*(a+d)+32

theorem comparison (size : vertexSize b r j m ≤ n) (p : H.Law α) (hq : RegularCopy e q)
    (e' : Erases H.rule d u t) (bnd : Bounds a u t)
    (here : P.Uses H.rule α) (there : L.Uses H.rule α)
    (k₀ : 2*labelRadius a d < K) (n₀ : 2*labelRadius a d < N)
    (phys : ∀ (i : Grid (d*N)) (w : U), FullShift f.cell D B n i w →
      ∀ g, Interlaces w (f.op (2*n*(d*K)) g) (f.op (2*n*(d*N)) g)
        ((box (2*n*d*(a+d+25))).sup (balanced f.cell D B))) (o₀ : Grid d → B) :
    P.ResetComparison L H.rule u t o₀ (labelRadius a d) := by
  intro g x o y m
  let w := L.W (center d o)
  have h : FullShift f.cell D B n (center d o) w := (L.window _).1
  have q := m.update k₀ n₀ o₀
  unfold labelRadius at k₀ n₀
  have patch : Patch f.cell D n a (a+d+19) (0 : Square K) o w
      x (Function.update x 0 o₀) y (Function.update y o o₀) :=
    ⟨by omega,by omega,by omega,cells pn P.mesh.period (by omega) (by omega) h,
      m.shrink (by unfold labelRadius; omega),q.shrink (by unfold labelRadius; omega),
      SingleChange.update 0 x o₀,SingleChange.update o y o₀⟩
  exact patch.linked size p hq bnd e' here there g
    (input_patch P L hq (by omega) (by omega) h _ (phys _ w h _))

end Onsiteability.Face.Reset

namespace Onsiteability.Face.Setup.InstalledTail
open Density.Texture Reset
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}
variable [Fintype B] [Finite G] {H : Setup S q b C M}

theorem reset_local (p : H.InstalledTail α) (adm : Admissible e f) (h : Erases H.rule d u t) :
    H.ResetLocal α u t d := by
  obtain ⟨a,bnd⟩ := bounds u t
  obtain ⟨z,v⟩ := adm.balanced_window D (2*n*d*(a+d+25)) pn S.period
  let K := M + z + 2*labelRadius a d + 1
  have big : 2*labelRadius a d < K := by unfold K; omega
  let _ : NeZero K := ⟨by omega⟩
  have grow (N : ℕ) : N ≤ d*N := Nat.le_mul_of_pos_left N (NeZero.pos d)
  have mk : M ≤ K := by unfold K; omega
  have zk : z ≤ K := by unfold K; omega
  have tail := p.2.2.2.2.2.2
  obtain ⟨P,l⟩ := tail _ (mk.trans (grow K))
  refine ⟨labelRadius a d,K,inferInstance,P,l,big,K,fun N _ hn ↦ ?_⟩
  obtain ⟨L,y⟩ := tail _ (mk.trans (hn.trans (grow N)))
  exact ⟨L,y,comparison p.2.2.2.2.1 p.2.2.2.2.2.1 p.1 h bnd l y big
    (big.trans_le hn) (v _ (zk.trans (grow K)) _ (zk.trans (hn.trans (grow N)))) _⟩

theorem common_density (p : H.InstalledTail α) (adm : Admissible e f) (h : Erases H.rule d u t) :
    ∃ F, DensityTail s S q b C H.rule α u t d F :=
  p.density h (p.reset_local adm h)

end Onsiteability.Face.Setup.InstalledTail
