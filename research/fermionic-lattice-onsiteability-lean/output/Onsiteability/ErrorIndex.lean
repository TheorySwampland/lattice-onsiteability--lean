import Onsiteability.GridIndex

/-!
# The positive index character of the physical grid error

The conjugating face product has a two-sided radius in the ambient
torus. Its restriction to the strip is never assumed to be a circuit.
-/

noncomputable section
namespace Onsiteability
namespace CircleNet
variable {s : CircleNet} {w : ℝ} {G : Type} [Group G]

theorem finite_error [Finite G] {X Y : G → U} {K : G → G → U}
    (hw : 0 ≤ w) (p : 24*w ≤ s.period) (r : ∀ g, s.Range (X g) w)
    (h : ∀ g l, s.Range (act (Y g) (X l)) w ∧
      ∀ t, s.flow (act (Y g) (X l)) w t = s.flow (X l) w t)
    (k : ∀ g l, s.Reads (K g l) w 1)
    (law : ∀ g l, X (g*l) = X g * act (Y g) (X l) * K g l) (g : G) (t : ℝ) :
    s.flow (X g) w t = 1 := by
  let a (g : G) := s.flow (X g) w t
  have pos (x : G) : 0 < a x := s.flow_pos _ _ _
  have mul (x y : G) : a (x*y) = a x * a y := by
    have b := (r x).compose (h x y).1 hw hw
    unfold a
    rw [← (r (x*y)).scale hw (by linarith : w ≤ w+w+w) (by linarith),
      law,b.product (k x y).2.1 (by linarith) hw (by linarith),
      (r x).product (h x y).1 hw hw (by linarith),(h x y).2,(k x y).2.2,mul_one]
  have one : a 1 = 1 := by
    have e := mul 1 1
    rw [one_mul] at e
    exact mul_left_cancel₀ (pos 1).ne' (e.symm.trans (mul_one _).symm)
  have z := finite_positive_character (fun g ↦ (a g:ℝ)) (fun g ↦ by exact_mod_cast pos g)
    (by exact_mod_cast one) (fun g l ↦ by exact_mod_cast mul g l) g
  change a g = 1
  exact_mod_cast z

end CircleNet

namespace Face
open Tangent
variable {N n D j k r m b : ℕ} {pn : 0 < n} {G B : Type} [Group G] [Group B] [Finite B]
  {e : Extension G B} {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U}
  {A T : G →* U} {P : Grid N → G →* U} {s : Section e}

theorem TileData.error_index (h : TileData e f D j r k pn v R Y)
    (eq : GridEquations s f n D j r k m Y v R A T P) (p : 0 < N)
    {z : CircleNet} (hn : threshold (bufferNat (r+1)) ≤ n)
    (step : z.Step (2*n*N) (radius r j m) (radius r j m))
    (room : 24*scale r j m ≤ z.period) (a : z.active = strip n N b) (wide : gridWidth r k j ≤ b)
    (g : G) : (measured z f.cell D).Reads (error A Y g) (scale r j m) 1 := by
  let _ : Finite G := Finite.of_equiv (Bit × B) (coordinates s)
  let Z := measured z f.cell D
  obtain ⟨_,_,_,_,_,_,_,err,_⟩ := eq
  have v : Z.Step (2*n*N) (radius r j m) (scale r j m) := step.increase (radius_le ..)
  have sub : Z.active ⊆ torus (2*n*N) := a ▸ strip_sub pn p b
  have c : strip n N (k+1+j) ⊆ Z.active := by
    change _ ⊆ z.active
    rw [a]
    exact strip_mono (by unfold gridWidth at wide; omega)
  have l (x : G) : LocalEven Z.whole (error A Y x) := (err x).1.mono (Finset.sup_mono c)
  have t (x : G) : Z.Range (error A Y x) (scale r j m) :=
    v.mobile le_rfl sub (l x) ((err x).2.widen (by unfold radius; omega))
  have y (x u : G) := v.ambient (scale_nonneg ..) room pn p (geo f.cell D) a
    (k := k+1+j) (j := j) (by unfold gridWidth at wide; omega) (by unfold radius; omega)
    (err u).2 (err u).1 (h.faces_motion p x)
  have k' (x u : G) : Z.Reads (fault (faces Y) x u) (scale r j m) 1 := by
    rw [h.faces_fault]
    exact h.faults_index p hn step room a wide x _
  exact ⟨l g,t g,CircleNet.finite_error (s := Z) (scale_nonneg ..) room t y k' (error_law A Y) g⟩

end Face
end Onsiteability
