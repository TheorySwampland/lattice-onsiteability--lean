import Onsiteability.FaceTail

/-!
# Face prototype, equation (7)

The same unitary table gives the full-parity extension, interior action
and unit flow at every cut. The table is constant on the compatible tail
of temporary ambient tori. No gate on a larger mesh has yet been chosen.
-/

noncomputable section
namespace Onsiteability
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {f : Family G}

def FaceTable (s : Section e) (f : Family G) : Prop :=
  ∃ D m r k N₀ : ℕ, 0 < D ∧ Nat.card B ∣ D ∧ 3*m*(3*m) ≤ r ∧
    ∃ (ρ : B → ℚ) (v R : Site → G →* U),
      (∀ x, Onsite e (Carrier.net D x) (v x) ∧ Reference e (Carrier.net D x) (v x)) ∧
      (∀ x, Onsite e (f.cell.net x ⊔ Carrier.net D x) (R x) ∧
        Reference e (f.cell.net x ⊔ Carrier.net D x) (R x)) ∧
      ∀ n ≥ N₀, ∀ pn : 0 < n, ∃ (S : B → U) (V : G →* U) (X : G → U) (N : ℕ),
        S 1 = 1 ∧ (∀ b, RimRealizes (Carrier.geometric D) pn 3 (S b) (ρ b)) ∧
        Onsite e ((square n).sup (Carrier.net D)) V ∧
        (∀ g, V g = onsiteProduct (square n).toList v g) ∧
        X 1 = 1 ∧ X (parity e) = regionParity ((square n).sup (f.cell.net ⊔ Carrier.net D)) ∧
        (∀ g, Bidirectional (f.cell.net ⊔ Carrier.net D) (square n) (3+m*m) (X g)) ∧
        (∀ g h, (belt n (r+1) (f.cell.geometric.join (Carrier.geometric D)) pn).Reads
          (Face.fault X g h) (6*width r) 1) ∧
        ∀ L, Compatible f.cell.q N L → square n ⊆ torus L ∧ f.Gates s L m (square n) ∧
          X = Face.onSquare s f L n D V S ∧
          ∀ g, Cut.AgreesOn (X g) (Face.stabilized f L v g)
            ((inset n (k+1)).sup (f.cell.net ⊔ Carrier.net D))

variable [Finite B]

theorem SquareTable.face_table (H : SquareTable s f) (he : Central e)
    (h : Admissible e f) : FaceTable s f := by
  obtain ⟨m,r,hr,ρ,j,_,o,shape,_,law,T⟩ := H
  obtain ⟨D,d,dv,v,R,a,c,U₀⟩ := Carrier.stabilized_table he f.cell o shape
  obtain ⟨k,K⟩ := Face.interior_tail h s
  let n₀ := max (threshold 8) (max (threshold (bufferNat r)) (threshold (bufferNat (r+1))))
  refine ⟨D,m,r,k,n₀,d,dv,hr,ρ,v,R,a,c,fun n hn pn ↦ ?_⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨hn₃,hn₄⟩ := max_le_iff.mp hn₂
  obtain ⟨S,one,z⟩ := U₀ n hn₁ pn
  obtain ⟨V,w,p,b⟩ := onsite_product_disk (A := square n) (Carrier.geometric D)
    (fun i _ ↦ (a i).1) 0
  obtain ⟨N₁,t⟩ := T n hn₃ pn
  obtain ⟨N₂,y⟩ := K n
  obtain ⟨N₃,u⟩ := Face.stable h s n D V S
  let N := max N₁ (max N₂ N₃)
  have small {L : ℕ} (l : Compatible f.cell.q N L) : Compatible f.cell.q N₁ L ∧
      Compatible f.cell.q N₂ L ∧ Compatible f.cell.q N₃ L := by
    obtain ⟨i,j'⟩ := max_le_iff.mp l.2.1
    obtain ⟨q,z'⟩ := max_le_iff.mp j'
    exact ⟨⟨l.1,i,l.2.2⟩,⟨l.1,q,l.2.2⟩,⟨l.1,z',l.2.2⟩⟩
  obtain ⟨M,l⟩ := compatible_large f.cell.positive N
  obtain ⟨gate,read⟩ := t M (small l).1
  have gt := f.cell.geometric.join (Carrier.geometric D)
  have q := Face.corrected_motion gate b (Face.rim_motion z)
  refine ⟨S,V,Face.onSquare s f M n D V S,N,one,z,w,p,
    Face.at_one s _ (Face.corrected_one one),Face.at_parity s _ (Face.corrected_one one),
    Face.full_motion s gt q,Face.unit_flow he hn₄ hr gate w b z read law,fun L hl ↦ ?_⟩
  obtain ⟨x,F,hF,ef,agree⟩ := y L (small hl).2.1
  have eq := u M L (small l).2.2 (small hl).2.2
  have gate' := (t L (small hl).1).1
  refine ⟨x,gate',eq,fun g X hx ↦ ?_⟩
  have m' := Face.square_agrees gate' w b z x hF agree g X hx
  rw [ef] at m'
  rw [eq,m']
  exact Face.promote (fun i ↦ (a i).1) p x g _ hx

theorem Admissible.face_table (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : FaceTable s f :=
  (h.disk_table he input).square_table.face_table he h

theorem Vanishing.face_table (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    FaceTable s f := (z.square_table he h).face_table he h

end Onsiteability
