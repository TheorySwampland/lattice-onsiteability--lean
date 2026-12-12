import Onsiteability.GridFault
import Onsiteability.OutputLabel

/-!
# A label on each tile and the kernel multiplier in formula (9)

The parity in the section multiplier is the parity of this particular
face, including its auxiliary modes. Its cancellation is tilewise.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

variable {N n D j k r : ℕ} {pn : 0 < n}
  {G B : Type} [Group G] [Group B] {e : Extension G B} (s : Section e)
  {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U} {P : Grid N → G →* U}

def pick (Y : Grid N → G → U) (P : Grid N → G →* U) (z : Grid N → B) (i : Grid N) :=
  Y i (lift s (z i)) * (P i (lift s (z i)))⁻¹

def control (Y : Grid N → G → U) (P : Grid N → G →* U) (z : Grid N → B) :=
  across (pick s Y P z)

def sliceFault (Y : Grid N → G → U) (g : G) (y : Grid N → B) :=
  faults Y g (fun i ↦ lift s (y i))

namespace TileData
variable (h : TileData e f D j r k pn v R Y)
  (b : ∀ i, Onsite e ((tile n i).sup (enlarged f.cell D)) (P i))
include h

theorem lift_kernel (a : KernelLaw e Y) (i : Grid N) (g : G) (l : Bit) :
    Y i (e.inl l * g) = kernelRep ((tile n i).sup (enlarged f.cell D)) l * Y i g := by
  rcases bit_cases l with rfl|rfl
  · rw [map_one,map_one,one_mul,one_mul]
  change Y i (parity e * g) = regionParity _ * _
  rw [a,(h.2.2 i).2.1]

include b

theorem pick_local (z : Grid N → B) : OnTiles (enlarged f.cell D) n (pick s Y P z) :=
  fun i ↦ ((h.2.2 i).2.2.1 _).localEven.mul ((b i).1 _).inv

theorem control_value (z : Grid N → B) :
    control s Y P z = across (fun i ↦ Y i (lift s (z i))) *
      (across fun i ↦ P i (lift s (z i)))⁻¹ := by
  have c : OnTiles (enlarged f.cell D) n (fun i ↦ P i (lift s (z i))) := fun i ↦ (b i).1 _
  have t := (geo f.cell D).separated
  unfold control pick
  rw [(h.on_tiles _).across_mul c.inv t pn,c.across_inv t pn]

theorem pick_covariance (a : KernelLaw e Y) (g : G) (y : Grid N → B) (i : Grid N) :
    Y i g * pick s Y P y i * (P i g)⁻¹ =
      fault (Y i) g (lift s (y i)) * pick s Y P (e.rightHom g • y) i := by
  let z := e.rightHom g • y
  let U := (tile n i).sup (enlarged f.cell D)
  let l := multiplier s g (y i)
  have m : g * lift s (y i) = e.inl l * lift s (z i) := multiplier_spec s g _
  have k : P i (e.inl l) = kernelRep U l := by rw [← parityPower_map,(b i).2]; rfl
  have p : Commute (kernelRep U l) (Y i (lift s (z i)) * (P i (lift s (z i)))⁻¹) :=
    (h.pick_local s b z i).commutes_kernel _
  have t : Y i (g * lift s (y i)) * (P i (g * lift s (y i)))⁻¹ = pick s Y P z i := by
    rw [m,h.lift_kernel a,map_mul,k,mul_inv_rev,← mul_assoc,mul_assoc (kernelRep _ _),
      p.eq,mul_inv_cancel_right]
    rfl
  change _ = _ * pick s Y P z i
  rw [← t,fault,map_mul,pick]
  group

theorem control_covariance (a : KernelLaw e Y) (g : G) (y : Grid N → B) :
    faces Y g * control s Y P y * (across fun i ↦ P i g)⁻¹ =
      sliceFault s Y g y * control s Y P (e.rightHom g • y) := by
  have t := (geo f.cell D).separated
  have x := h.on_tiles (fun _ ↦ g)
  have q := h.pick_local s b y
  have r' : OnTiles (enlarged f.cell D) n (fun i ↦ P i g) := fun i ↦ (b i).1 _
  have l : OnTiles (enlarged f.cell D) n (fun i ↦ fault (Y i) g (lift s (y i))) :=
    (x.mul (h.on_tiles (fun i ↦ lift s (y i)))).mul
      (h.on_tiles (fun i ↦ g * lift s (y i))).inv
  unfold faces control sliceFault faults
  rw [← x.across_mul q t pn,← r'.across_inv t pn,← (x.mul q).across_mul r'.inv t pn,
    ← l.across_mul (h.pick_local s b _) t pn]
  exact congrArg across (funext (h.pick_covariance s b a g y))

end TileData
end Onsiteability.Face
