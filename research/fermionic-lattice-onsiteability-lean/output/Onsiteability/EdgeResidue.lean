import Onsiteability.EdgePadding

/-!
# The exact new residue on the enlarged grid

The twisted product uses the full enlarged reference. In particular
the added factors do act on the second control.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}

def combined (s : Section e) (Y : Grid N → G → U) (P : Grid N → G →* U)
    (E : Side → Grid N → B → B → Circuit) (z : Grid N → B) :=
  control s Y P z * second E z

def reduced (s : Section e) (A' T' : G →* U) (Y : Grid N → G → U) (P : Grid N → G →* U)
    (E : Side → Grid N → B → B → Circuit) :=
  output s A' T' (combined s Y P E)

def residualRange (b r j m : ℕ) :=
  edgeRange b (radius r j m) + (j+m+j) + edgeRange b (radius r j m)

theorem stationary_act {L a : ℕ} {w x : U} {t : Site → Region}
    (h : Mobile t (torus L) L 0 w) (v : Mobile t (torus L) L a x) :
    Mobile t (torus L) L a (act w x) := by
  have m' := (h.mul v).mul h.inv
  rw [zero_add,Nat.add_zero] at m'
  exact m'

namespace GridEquations
variable (eq : GridEquations s f n D j r k m Y v R A T P)
  (pad : CommonPad e f.cell D (2*n*N) m q A T Q A' T')
  (H : OpenGates s f.cell D n b (radius r j m) A T Y P E)
  (pn : 0 < n) (p : 0 < N) (room : edgeMargin b (radius r j m) ≤ n)
include eq

include pad in
theorem after_edge (E : Side → Grid N → B → B → Circuit) (g : B) (z : Grid N → B) :
    reduced s A' T' Y P E g z =
      (second E z)⁻¹ * initial s A T Y P g z * act (T' (lift s g)) (second E (g⁻¹ • z)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_,_,_,_,_⟩ := eq
  have a := pad.cancel (lift s g) (c (g⁻¹ • z)).localEven
  simp only [reduced,initial,output,residue,proj_lift,smul_inv_smul,combined,act]
  calc
    _ = (second E z)⁻¹ * (control s Y P z)⁻¹ *
        (A' (lift s g) * control s Y P (g⁻¹ • z) * (T' (lift s g))⁻¹) *
        (T' (lift s g) * second E (g⁻¹ • z) * (T' (lift s g))⁻¹) := by group
    _ = _ := by rw [a]; group

include H pn p room

theorem combined_motion (z : Grid N → B) :
    Mobile (balanced f.cell D B) (torus (2*n*N)) (2*n*N)
      (j + edgeRange b (radius r j m)) (combined s Y P E z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_,_,_,_,_⟩ := eq
  exact ((c z).extend (balanced_geo _ _ _).separated (fun _ _ ↦ le_sup_left)).mul
    (H.physical pn room p z).2

include pad

theorem combined_commutes (z : Grid N → B) :
    Commute (T' (parity e)) (combined s Y P E z) := by
  rw [pad.ref.2]
  exact (eq.combined_motion H pn p room z).localEven.commutes_parity

theorem reduced_value (a : G) (z : Grid N → B) :
    reduced s A' T' Y P E (e.rightHom a) z =
      (combined s Y P E z)⁻¹ * A' a * combined s Y P E ((e.rightHom a)⁻¹ • z) * (T' a)⁻¹ :=
  output_eval s (pad.input.2.trans pad.ref.2.symm) (eq.combined_commutes pad H pn p room) a z

theorem reduced_mul (g h : B) (z : Grid N → B) :
    reduced s A' T' Y P E (g*h) z = reduced s A' T' Y P E g z *
      act (T' (lift s g)) (reduced s A' T' Y P E h (g⁻¹ • z)) :=
  output_mul s (pad.input.2.trans pad.ref.2.symm) (eq.combined_commutes pad H pn p room) g h z

theorem reduced_grid (wide : gridWidth r k j ≤ b) (g : B) (z : Grid N → B) :
    LocalEven ((strip n N b).sup (balanced f.cell D B)) (reduced s A' T' Y P E g z) ∧
    Mobile (balanced f.cell D B) (torus (2*n*N)) (2*n*N)
      (residualRange b r j m) (reduced s A' T' Y P E g z) := by
  rw [eq.after_edge pad]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u,_⟩ := eq
  have a := H.physical pn room p z
  have l := H.physical pn room p (g⁻¹ • z)
  have t := pad.stationary (lift s g)
  have y := (balanced_geo f.cell D B).separated
  have i := (u g z).2.extend y (fun _ _ ↦ le_sup_left)
  have left : LocalEven ((strip n N b).sup (balanced f.cell D B)) (initial s A T Y P g z) :=
    ((u g z).1.mono (Finset.sup_mono (strip_mono wide))).mono
      (Finset.sup_mono_fun fun _ _ ↦ le_sup_left)
  constructor
  · have lr := spread_strip (k := b) pn p y t l.1
    rw [Nat.add_zero] at lr
    exact (a.1.inv.mul left).mul lr
  · unfold residualRange
    exact (a.2.inv.mul i).mul (stationary_act t l.2)

end GridEquations
end Onsiteability.Face
