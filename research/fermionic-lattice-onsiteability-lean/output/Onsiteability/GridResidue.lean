import Onsiteability.GridLabel

/-! # Exact output residue and its support and propagation for fixed labels -/

noncomputable section
namespace Onsiteability.Face
open Tangent

def gridWidth (r k j : ℕ) := max (k+1+j) (r+1) + j

variable {N n D j k r m : ℕ} {pn : 0 < n}
  {G B : Type} [Group G] [Group B] {e : Extension G B} (s : Section e)
  {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U} {P : Grid N → G →* U}
  {A T : G →* U}

def initial (s : Section e) (A T : G →* U) (Y : Grid N → G → U) (P : Grid N → G →* U) :=
  output s A T (control s Y P)

namespace TileData
variable (h : TileData e f D j r k pn v R Y) (p : 0 < N)
  (b : ∀ i, Onsite e ((tile n i).sup (enlarged f.cell D)) (P i))
  (q : ∀ i g, Mobile (enlarged f.cell D) (tile n i) (2*n*N) 0 (P i g))
  (a : Onsite e ((torus (2*n*N)).sup (enlarged f.cell D)) A)
  (t : Onsite e ((torus (2*n*N)).sup (enlarged f.cell D)) T)
include h p

include q in
theorem control_motion (z : Grid N → B) :
    Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) j (control s Y P z) :=
  across_motion (geo f.cell D).separated pn p (u := pick s Y P z)
    (fun i ↦ ((h.2.2 i).2.2.1 _).mul (q i _).inv)

include q in
theorem initial_motion (am : ∀ g, Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) m (A g))
    (tm : ∀ g, Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) 0 (T g)) (g : B) (z : Grid N → B) :
    Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) (j+m+j) (initial s A T Y P g z) :=
  (((h.control_motion s p q _).inv.mul (am (lift s g))).mul
    (h.control_motion s p q (g⁻¹ • z))).mul (tm _).inv

include b t

theorem control_commutes (z : Grid N → B) : Commute (T (parity e)) (control s Y P z) := by
  rw [t.2]
  exact ((h.pick_local s b z).total pn p).commutes_parity

include a

theorem initial_value (g : G) (z : Grid N → B) :
    initial s A T Y P (e.rightHom g) z =
      (control s Y P z)⁻¹ * A g * control s Y P ((e.rightHom g)⁻¹ • z) * (T g)⁻¹ :=
  output_eval s (a.2.trans t.2.symm) (h.control_commutes s p b t) g z

theorem initial_mul (g l : B) (z : Grid N → B) :
    initial s A T Y P (g*l) z = initial s A T Y P g z *
      act (T (lift s g)) (initial s A T Y P l (g⁻¹ • z)) :=
  output_mul s (a.2.trans t.2.symm) (h.control_commutes s p b t) g l z

theorem initial_primitive (i : Grid N) (g : B) (z : Grid N → B) :
    initial s A T Y P g z * act (T (lift s g))
      (initial s A T Y P ((g⁻¹ • z) i) (g⁻¹ • z)) = initial s A T Y P (z i) z :=
  output_primitive s (a.2.trans t.2.symm) (h.control_commutes s p b t)
    (fun y ↦ y i) (fun _ _ ↦ rfl) g z

variable (u : KernelLaw e Y) (prod : ∀ g, T g = across (fun i ↦ P i g))
include u prod

theorem initial_grid (g : G) (z : Grid N → B) :
    initial s A T Y P (e.rightHom g) z =
      act (control s Y P z)⁻¹ (error A Y g * sliceFault s Y g ((e.rightHom g)⁻¹ • z)) := by
  have q' := h.control_covariance s b u g ((e.rightHom g)⁻¹ • z)
  rw [smul_inv_smul,← prod] at q'
  rw [h.initial_value s p b a t,act,inv_inv,mul_assoc _ (error A Y g * sliceFault ..),
    mul_assoc (error A Y g),← q',error]
  group

include q in
theorem initial_local (ea : ∀ g, A g = stabilized f (2*n*N) v g) (g : B) (z : Grid N → B) :
    LocalEven ((strip n N (gridWidth r k j)).sup (enlarged f.cell D)) (initial s A T Y P g z) := by
  have e' := h.initial_grid s p b a t u prod (lift s g) z
  rw [proj_lift] at e'
  rw [e',gridWidth]
  refine spread_strip pn p (geo f.cell D).separated (h.control_motion s p q z).inv ?_
  exact ((h.error_local p a ea _).mono (Finset.sup_mono (strip_mono (le_max_left ..)))).mul
    ((h.faults_local _ _).mono (Finset.sup_mono (strip_mono (le_max_right ..))))

end TileData
end Onsiteability.Face
