import Onsiteability.ProgramReturn

/-! # One period and uniform bounds for a corrected quantum program -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

theorem on_grid {l P : ℕ} (h : Admissible e f) (pl : 0 < l) (div : f.cell.q ∣ l)
    (p : 0 < P) (tail : ∀ N : ℕ, M ≤ N → 2 ≤ N → P ∣ l*N →
      (∀ g, LocalEven ((torus (l*N)).sup f.cell.net) (f.op (l*N) g)) →
      OnsiteAdAt e f r (l*N)) : StablyOnsite e f := by
  apply (scalar_lift h).mp
  obtain ⟨n,_,v⟩ := h
  refine ⟨l*P,max n (l*max M 2),r,Nat.mul_pos pl p,dvd_trans div (dvd_mul_right ..),fun L hL ↦ ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hL.2.1
  have z := dvd_trans (dvd_mul_left P l) hL.2.2
  obtain ⟨N,rfl⟩ := dvd_trans (dvd_mul_right l P) hL.2.2
  obtain ⟨t,y⟩ := max_le_iff.mp (Nat.le_of_mul_le_mul_left b pl)
  have g := v _ ⟨hL.1,a,dvd_trans div (dvd_mul_right ..)⟩
  exact tail N t y z (fun x ↦ (g.1 x).2.local_value)

variable {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}

def Potential (s : Section e) (S : Mesh s f D j r k m pn v R X M)
    (q : Site → G →* U) (b : ℕ) (C : EdgeRule B) (V : VertexRule B) (α : VertexPhase B)
    (u t : Bits B) (d : ℕ) [NeZero d] (F : Density.Rule B Angle) : Prop :=
  ∀ (N : ℕ) [NeZero N], M ≤ N → 2 ≤ N →
    ∃ (L : Setup S q b C (d*N)) (δ : B → (Grid (d*N) → B) → Phase),
      L.Uses V α ∧ ScalarLaw s L.A L.T (L.explicitControl V u t) δ ∧
      ∀ g, ∃ y : Angle, ∀ x : Config B, Periodic (d*N) x →
        Additive.ofMul (inputPhase δ g (onGrid (d*N) x)) =
          y + (blocked d N (g • x) F - blocked d N x F)

theorem Potential.stable [Finite B] {F : Density.Rule B Angle}
    (y : Potential s S q b C V α u t d F) (h : Admissible e f) (he : Central e)
    (hq : RegularCopy e q) (hD : 0 < D) (size : vertexSize b r j m ≤ n)
    (erase : Erases V d u t) : StablyOnsite e f := by
  let _ := Fintype.ofFinite B
  obtain ⟨l,hf⟩ := bounded_support F
  obtain ⟨a,ha⟩ := bounds u t
  let r' := price B D n a d (coloringBound (2*n*l))
  have pc : 0 < colorsPeriod n 0 (reach a d) := Nat.succ_pos _
  have pd := NeZero.pos d
  refine on_grid (r := r') (M := M) h (Nat.mul_pos (by positivity : 0 < 2*n) pd)
    (dvd_mul_of_dvd_left S.period d) (Nat.mul_pos pc (Nat.succ_pos (2*(2*n*l)))) ?_
  intro N m hN color phys
  rw [Nat.mul_assoc (2*n) d N] at color phys ⊢
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨L,δ,t,w,a'⟩ := y N m hN
  obtain ⟨I,i,⟨p⟩⟩ := letters s he (2*n*(d*N))
  obtain ⟨W,δ',g⟩ := t.quantum hq size erase ha (dvd_trans (dvd_mul_right ..) color) hN p
  have eq := (t.explicit_law hq size erase).2.unique w g.2.2.2.1
  subst δ'
  exact g.potential hq hD phys hf (dvd_trans (dvd_mul_left ..) color) a'

end Onsiteability.Face
