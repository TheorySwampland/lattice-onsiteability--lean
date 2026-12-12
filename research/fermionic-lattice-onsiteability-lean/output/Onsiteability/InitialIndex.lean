import Onsiteability.ErrorIndex

/-! # Unit flow of the actual output residue and its two-label primitive -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {N n D j k r m b : ℕ} {pn : 0 < n} {G B : Type} [Group G] [Group B] [Finite B]
  {e : Extension G B} {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U}
  {A T : G →* U} {P : Grid N → G →* U} {s : Section e}

namespace TileData
variable (h : TileData e f D j r k pn v R Y) (eq : GridEquations s f n D j r k m Y v R A T P)
  (p : 0 < N) {z : CircleNet} (hn : threshold (bufferNat (r+1)) ≤ n)
  (step : z.Step (2*n*N) (radius r j m) (radius r j m))
  (room : 24*scale r j m ≤ z.period) (a : z.active = strip n N b) (wide : gridWidth r k j ≤ b)
include h eq p hn step room a wide

theorem initial_index (g : B) (y : Grid N → B) :
    (measured z f.cell D).Reads (initial s A T Y P g y) (scale r j m) 1 := by
  let Z := measured z f.cell D
  let x := lift s g
  let d := fun i ↦ lift s ((g⁻¹ • y) i)
  let U := error A Y x * faults Y x d
  let W := (control s Y P y)⁻¹
  let w := scale r j m
  let M := max (k+1+j) (r+1)
  have u := h.error_index eq p hn step room a wide x
  have v := h.faults_index p hn step room a wide x d
  obtain ⟨_,_,_,_,_,_,_,err,_,c,_,formula,_,supp,_⟩ := eq
  have st : Z.Step (2*n*N) (radius r j m) w := step.increase (radius_le ..)
  have pos := scale_nonneg r j m
  have rm : 24*w ≤ Z.period := room
  have e : initial s A T Y P g y = act W U := by
    have b := formula (lift s g) y
    rw [proj_lift] at b
    exact b
  have sub : Z.active ⊆ torus (2*n*N) := a ▸ strip_sub pn p b
  have l : LocalEven ((strip n N M).sup (enlarged f.cell D)) U :=
    (((err x).1).mono (Finset.sup_mono (strip_mono (le_max_left ..)))).mul
      ((h.faults_local x d).mono (Finset.sup_mono (strip_mono (le_max_right ..))))
  have q := ((err x).2).mul (h.faults_motion p x d)
  have size : j + (m+j+(j+j+j)) + j ≤ radius r j m := by unfold radius; omega
  obtain ⟨actR,actE⟩ := st.ambient pos rm pn p (geo f.cell D) a wide size q l (c y).inv
  have loc : LocalEven Z.whole U := u.1.mul v.1
  have ur : Z.Range U w := st.mobile le_rfl sub loc (q.widen (by omega))
  have lc : LocalEven Z.whole (initial s A T Y P g y) := by
    have t : strip n N (gridWidth r k j) ⊆ Z.active := by
      change _ ⊆ z.active
      rw [a]
      exact strip_mono wide
    exact (supp g y).1.mono (Finset.sup_mono t)
  refine ⟨lc,?_,fun t ↦ ?_⟩
  · rw [e]
    exact actR
  rw [e]
  refine (actE t).trans ?_
  have t₁ := ur.scale pos (by linarith : w ≤ w+w) (by linarith) t
  exact t₁.symm.trans ((u.2.1.product v.2.1 pos pos (by change 8*(w+w) ≤ Z.period; linarith) t).trans
    (by rw [u.2.2,v.2.2,one_mul]))

theorem edge_index (i l : Grid N) (x y : B) :
    (measured z f.cell D).Reads (edge s A T Y P i l x y) (scale r j m) 1 :=
  h.initial_index eq p hn step room a wide x (pairLabel i l x y)

end TileData
end Onsiteability.Face
