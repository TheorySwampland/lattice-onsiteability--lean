import Onsiteability.InputSite

/-! # The stabilized input intertwines on exactly the reset window -/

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

open Relabel

theorem input_patch (P : Setup S q b C (d*K)) (L : Setup S q b C (d*N))
    (hq : RegularCopy e q) (p : 2*(l+4) < K) (y : 2*(l+4) < N)
    (h : FullShift f.cell D B n (center d o) w) (g : G)
    (a : Interlaces w (f.op (2*n*(d*K)) g) (f.op (2*n*(d*N)) g)
      ((box (2*n*d*l)).sup (balanced f.cell D B))) :
    Interlaces w (P.A g) (L.A g) (region (balanced f.cell D B) (2*n*d) l (0 : Square K)) := by
  have hd := NeZero.pos d
  have sub := origin_sub (d := d) (r := l) pn (by omega : 2*(l+1) < K)
  have pairs := cells (r := l+3) pn P.mesh.period p y h
  refine Interlaces.aggregate fun x hx ↦ ?_
  have hx' : x ∈ torus (2*n*(d*K)) := by
    rw [← Nat.mul_assoc (2*n) d K]
    exact window_subset (Nat.mul_pos (by positivity) (NeZero.pos K)) _ _ hx
  have hx'' : x ∈ torus (2*n*(d*N)) :=
    room (r := l) (by omega) pn hd (box_mono (Nat.mul_le_mul_left _ (Nat.le_succ l)) (sub hx))
  have hy : placeAt n (center d o) x ∈ torus (2*n*(d*N)) := member
    (Nat.mul_pos (by positivity) L.mesh.positive) _ _
  have u := (h.site P.mesh.period hx'').2.1
  have eq : act w (P.mesh.aux x g) = L.mesh.aux (placeAt n (center d o) x) g := by
    obtain ⟨z,hz,k',t,ht,e,v⟩ := central_tile pn p o hx
    have m := (pairs z hz k').carrier P.mesh L.mesh ht g
    rw [e,v] at m
    exact m
  have z : act w (aux P x g) = aux L (placeAt n (center d o) x) g := by
    rw [aux,aux,act_mul,eq,hq.2 _ _ _ (h.2 x hx'')]
  have v := aux_local P hq hx' g
  have m : Carries (aux P x g) (balanced f.cell D B x) (balanced f.cell D B x) :=
    fun _ e ↦ v.ad_mem e
  exact ((a.mono (Finset.le_sup (sub hx))).compose (Interlaces.of_act z _) m).replace
    (input_site P hq hx' g) (input_site L hq hy g) u

end Onsiteability.Face.Reset
