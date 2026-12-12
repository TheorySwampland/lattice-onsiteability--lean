import Onsiteability.ImageCorrection

/-!
# Exact stable onsiteability under the computed scalar image test

The four controlled products, the signed correction and the last
diagonal primitive use one period and a common physical device.
-/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable [Fintype B] {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B}
  {u t : Bits B} {F : B → Density.Rule (Grid d → B) Angle}

def tests (n a d l : ℕ) := colorsPeriod n 0 (reach a d) *
  ((2*(2*n*d+2*n*d*2)+1) * (2*(2*n*d+2*n*d*l)+1))

theorem tests_pos (n a d l : ℕ) : 0 < tests n a d l :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem DensityTail.stable (tail : DensityTail s S q b C V α u t d F)
    (h : Admissible e f) (he : Central e) (hq : RegularCopy e q) (col : HasColumns s q)
    (hD : 0 < D) (size : vertexSize b r j m ≤ n) (erase : Erases V d u t)
    (o : Grid d → B) (im : ∀ z a b c, Lifts (recenter F z) a b c → InImage s (strong o c)) :
    StablyOnsite e f := by
  obtain ⟨χ,z,g,hχ,y⟩ := tail.final_rule he o im
  obtain ⟨K,program⟩ := tail
  obtain ⟨l,hg⟩ := bounded_support g
  obtain ⟨a,ha⟩ := bounds u t
  let cost := price B D n a d (Texture.finalCost (2*n*d) (2*n*d) l)
  have hd := NeZero.pos d
  have hb := Fintype.card_pos (α := B)
  refine on_grid (r := cost) (M := K) h (Nat.mul_pos (Nat.mul_pos (by positivity : 0 < 2*n) hd) hb)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left S.period d) (Fintype.card B))
    (tests_pos n a d l) ?_
  intro N cm N2 period phys
  rw [Nat.mul_assoc (2*n*d),Nat.mul_assoc (2*n)] at period phys ⊢
  have hN := N2.trans (Nat.le_mul_of_pos_left N hb)
  let _ : NeZero (Fintype.card B*N) := ⟨by omega⟩
  obtain ⟨L,δ,i,w,v⟩ := program (Fintype.card B*N) (cm.trans (Nat.le_mul_of_pos_left N hb))
  obtain ⟨I,inst,⟨p⟩⟩ := letters s he (2*n*(d*(Fintype.card B*N)))
  have first : colorsPeriod n 0 (reach a d) ∣ 2*n*(d*(Fintype.card B*N)) :=
    dvd_trans (dvd_mul_right ..) period
  obtain ⟨W,δ',c⟩ := i.quantum hq size erase ha first hN p
  have eq := (i.explicit_law hq size erase).2.unique w c.2.2.2.1
  subst δ'
  have m := c.stage hq col v
  have other : (2*(2*n*d+2*n*d*2)+1) * (2*(2*n*d+2*n*d*l)+1) ∣ 2*n*(d*(Fintype.card B*N)) :=
    dvd_trans (dvd_mul_left ..) period
  obtain ⟨Y,k,b⟩ := y.realize hχ hg pn hN m
    (dvd_trans (dvd_mul_right ..) other) (dvd_trans (dvd_mul_left ..) other)
  exact c.finish hq hD phys k b

end Onsiteability.Face
