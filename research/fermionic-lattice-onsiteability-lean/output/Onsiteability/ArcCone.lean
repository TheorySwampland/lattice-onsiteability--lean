import Onsiteability.CircleWindow

/-!
# Circuit light cones in a lifted arc coordinate

Gate diameter is tested in the physical lattice metric. The coordinate
need only be controlled for sites in the active set.
-/

noncomputable section
namespace Onsiteability.CircleNet

variable (s : CircleNet)

def Step (L r : ℕ) (e : ℝ) : Prop :=
  ∀ x ∈ s.active, ∀ y ∈ s.active, Near L r x y → ∀ k : ℤ,
    ∃ j : ℤ, |s.lift x k - s.lift y j| ≤ e

def grow (a b e : ℝ) (i : ℕ) := s.slice (a-i*e) (b+i*e)

variable {s} {L r : ℕ} {e w : ℝ} {C : Circuit}

theorem grow_sub (s : CircleNet) (a b : ℝ) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    {i : ℕ} (hi : i ≤ r) : s.grow a b e i ⊆ s.slice (a-w) (b+w) := by
  have h := (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ r by exact_mod_cast hi) he).trans hw
  exact s.slice_mono (sub_le_sub_left h a) (add_le_add_right h b)

theorem Step.cone (h : s.Step L r e) (a b : ℝ) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (hc : C.length ≤ r) : LightCone L r s.active (s.slice (a-w) (b+w)) C.length (s.grow a b e) := by
  refine ⟨fun i hi ↦ s.grow_sub a b he hw (hi.trans hc),fun i _ ↦ ?_⟩
  have inc : (i:ℝ)*e ≤ ((i+1:ℕ) : ℝ)*e :=
    mul_le_mul_of_nonneg_right (by simp) he
  refine ⟨s.slice_mono (sub_le_sub_left inc a) (add_le_add_right inc b),fun x hx y hy near ↦ ?_⟩
  obtain ⟨m,k,hk,tk⟩ := s.mem.mp hx
  obtain ⟨j,hj⟩ := h x m y hy near k
  obtain ⟨p,q⟩ := abs_le.mp hj
  apply s.mem.mpr
  refine ⟨hy,j,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem Step.localize (h : s.Step L r e) (a b : ℝ) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (hc : ValidCircuit s.n s.active L r C) {X : Op} (hx : X ∈ localAlg (s.arc a b)) :
    conjugate (value C) X ∈ localAlg (s.arc (a-w) (b+w)) ∧
      conjugate (value C) X = conjugate (value (cutoff (s.slice (a-w) (b+w)) C)) X := by
  have hx' : X ∈ localAlg ((s.grow a b e 0).sup s.n) := by simpa [grow,arc] using hx
  have h' := circuit_lightCone s.separated hc.2 (h.cone a b he hw hc.1) hx'
  exact ⟨localAlg_mono (Finset.sup_mono (s.grow_sub a b he hw hc.1)) h'.1,h'.2⟩

theorem Step.expands (h : s.Step L r e) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (hc : ValidCircuit s.n s.active L r C) : s.Expands (value C) w :=
  fun a b _ _ hx ↦ (h.localize a b he hw hc hx).1

theorem Step.range (h : s.Step L r e) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (hc : ValidCircuit s.n s.active L r C) : s.Range (value C) w := by
  refine ⟨Cut.preserves_even hc.local_value.2,h.expands he hw hc,?_⟩
  rw [← adjCircuit_value]
  exact h.expands he hw hc.adj

theorem enlarge_circuit {D : Finset Site} (hd : D ⊆ s.active)
    (h : ValidCircuit s.n D L r C) : ValidCircuit s.n s.active L r C :=
  ⟨h.1,fun l hl ↦ (h.2 l hl).enlarge (Finset.coe_subset.mpr hd)⟩

end Onsiteability.CircleNet
