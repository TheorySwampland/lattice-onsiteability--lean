import Onsiteability.ModePairing

/-! # Exact transport of the face, open-edge and vertex factors -/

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


omit [NeZero d] [NeZero K] [NeZero N] in
theorem moved (P : Setup S q b C (d*K)) (L : Setup S q b C (d*N))
    {i : Grid (d*K)} {j : Grid (d*N)} (h : Paired f.cell D B n i j w) {a : U}
    (m : a.val ∈ localAlg ((box (2*n)).sup (balanced f.cell D B))) :
    act w (act (P.W i) a) = act (L.W j) a := by
  rw [act_act]
  exact Subtype.ext (h.balanced_agrees (P.window i).1 (L.window j).1
    (Paired.sub P.mesh) (Paired.sub L.mesh) _ m)

variable (P : Setup S q b C (d*K)) (L : Setup S q b C (d*N))

omit [NeZero d] in
theorem Cells.first_move (h : Cells f.cell D B n d i o l w)
    (m : MatchAt l i x o y) :
    Translated (blockEquiv d K) (blockEquiv d N) i o l w (first P (board x)) (first L (board y)) := by
  intro z hz a
  apply (h z hz a).choice P.mesh L.mesh
  rw [board_at,board_at,m z hz]

theorem Cells.open_move (h : Cells f.cell D B n d i o l w)
    (size : vertexSize b r j m ≤ n) (p : MatchAt (l+(a+d+1)) i x o y) :
    Translated (atBond d K) (atBond d N) i o l w (opened P (board x)) (opened L (board y)) := by
  rintro z hz ⟨b',k'⟩
  let I := blockEquiv d K (i+reduce K z,k')
  let J := blockEquiv d N (o+reduce N z,k')
  have y₁ : board x I = board y J := congrArg Prod.fst ((fine (p.slide hz)).corner k')
  have y₂ : board x (b'.next I) = board y (b'.next J) := (fine (p.slide hz)).adjacent k' b'
  change act w (value (install n P.W C b' I (board x I) (board x (b'.next I)))) =
    value (install n L.W C b' J (board y J) (board y (b'.next J)))
  rw [install_value,install_value,y₁,y₂]
  apply moved P L (h z hz k')
  exact localAlg_mono (Finset.sup_mono (rect_box _ (vertex_lengths size).1 _))
    ((P.installed.2.1 b' _ _).2.1.local_value.1)

theorem BlockPair.vertex (h : BlockPair f.cell D B n d i o w) (size : vertexSize b r j m ≤ n)
    (law : H.Law α) (p : Fine (a+d) i x o y) (g : B) (k' : Grid d) :
    act w (applyRule P.W H.rule g (board x) (blockEquiv d K (i,k'))) =
      applyRule L.W H.rule g (board y) (blockEquiv d N (o,k')) := by
  rw [applyRule,applyRule,p.corner]
  apply moved P L (h k')
  have l : corner n (edgeLoss b (radius r j m)) S.start ⊆ box (2*n) :=
    fun _ t ↦ (home_offset pn S.large (vertex_lengths size).2.2.1 t).1
  exact localAlg_mono (Finset.sup_mono l) (law.1 g _).1

theorem BlockPair.gather (h : BlockPair f.cell D B n d i o w) (size : vertexSize b r j m ≤ n)
    (law : H.Law α) (p : Fine (a+d) i x o y) (g : B) :
    act w (gathered d P.W H.rule g (board x) i) = gathered d L.W H.rule g (board y) o := by
  unfold gathered Parallel.over
  change MulAut.conj w _ = _
  rw [map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun l _ ↦ h.vertex P L size law p g l))

end Onsiteability.Face.Reset
