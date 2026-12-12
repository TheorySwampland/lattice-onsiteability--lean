import Onsiteability.EdgeImplementation

/-! # Actual two-label gates on every straight edge with all lengths fixed in advance -/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

def edgeMargin (b J : ℕ) := b+J
def edgeLoss (b J : ℕ) := edgeMargin b J + 6*(J*J)
def edgeSize (r b J : ℕ) := max (threshold (bufferNat (r+1))) (edgeMargin b J + 12*(J*J))

variable {N n D j k r m b J : ℕ} {pn : 0 < n} {G B : Type} [Group G] [Group B]
  {e : Extension G B} {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U}
  {A T : G →* U} {P : Grid N → G →* U} {s : Section e}

def OpenGates (s : Section e) (c : Cell) (D n b J : ℕ) (A T : G →* U)
    (Y : Grid N → G → U) (P : Grid N → G →* U) (E : Side → Grid N → B → B → Circuit) :=
  ∀ d i x y, (E d i x y).length = 4 ∧
    ValidCircuit (balanced c D B) (d.middle n b (edgeMargin b J) i) (2*n*N) (gateBound b J)
      (E d i x y) ∧
    Cut.AgreesOn (value (E d i x y)) (edge s A T Y P i (d.next i) x y)
      ((d.middle n b (edgeLoss b J) i).sup (balanced c D B))

theorem TileData.open_gates [Finite B] (h : TileData e f D j r k pn v R Y)
    (eq : GridEquations s f n D j r k m Y v R A T P) (p : 3 ≤ N)
    (wide : gridWidth r k j ≤ b) (hn : edgeSize r b (radius r j m) ≤ n) :
    ∃ E, OpenGates s f.cell D n b (radius r j m) A T Y P E := by
  obtain ⟨q,z⟩ := max_le_iff.mp hn
  let J := radius r j m
  let M := n - edgeMargin b J
  have pb : 0 < b := by unfold gridWidth at wide; omega
  have t : 0 < J := radius_pos ..
  have a : 12*(J*J) ≤ M := Nat.le_sub_of_add_le (by rw [add_comm]; exact z)
  have pm : 0 < M := lt_of_lt_of_le (by positivity) a
  have len : M+b+J ≤ n := by unfold M edgeMargin at *; omega
  have room : 24*scale r j m ≤ 2*M := by
    change 24*((J:ℝ)*J) ≤ 2*M
    have c : 12*((J:ℝ)*J) ≤ M := by exact_mod_cast a
    linarith
  have offset : n-M = edgeMargin b J := Nat.sub_sub_self (by omega)
  have law (d : Side) (i : Grid N) (x y : B) := Side.implementation pn p pm pb
    (by omega : M+b ≤ n) t a B (h.straight_index eq p q pm room wide len d i x y)
  choose E l v' a' using law
  refine ⟨E,fun d i x y ↦ ⟨l d i x y,?_,?_⟩⟩
  · have c := v' d i x y
    rw [offset] at c
    exact c
  have c := a' d i x y
  rw [offset] at c
  exact c

end Onsiteability.Face
