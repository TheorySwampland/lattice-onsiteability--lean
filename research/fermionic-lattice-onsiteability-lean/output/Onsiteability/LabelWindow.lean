import Onsiteability.ExplicitControl
import Onsiteability.LocalIncrement

/-!
# A common label window for the incidence and corrected edge gates

The radius is measured in the original face grid. A single extra block
of labels on each side accommodates the signed order correction.
-/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Interaction SignWord
open Onsiteability.Texture

variable {B : Type} {d N a : ℕ} [NeZero N] {u t : Bits B}
  {i : Square N} {x y : Config B}

def SameAt (r : ℕ) (p : Site) (x y : Config B) : Prop :=
  ∀ z ∈ box r, x (p+z) = y (p+z)

def Bounds (r : ℕ) (u t : Bits B) := Depends r u ∧ Depends r t

theorem bounds (u t : Bits B) : ∃ a, Bounds a u t := by
  obtain ⟨r,h⟩ := bounded_support u
  obtain ⟨k,b⟩ := bounded_support t
  exact ⟨max r k,fun x y p ↦ h x y (fun _ hz ↦ p _ (box_mono (le_max_left ..) hz)),
    fun x y p ↦ b x y (fun _ hz ↦ p _ (box_mono (le_max_right ..) hz))⟩

theorem SameAt.smul [Group B] {p : Site} (e : SameAt a p x y) (g : B) :
    SameAt a p (g • x) (g • y) := fun v hv ↦ congrArg (fun b ↦ g*b) (e v hv)

theorem coarse_offset (h : Periodic (d*N) x) (i : Square N) (z k : Site) :
    x (shift d (rep (i + reduce N z)) + k) =
      x (shift d (rep i) + (shift d z + k)) := by
  obtain ⟨l,t⟩ := rep_offset i z
  rw [t,shift_add,← shift_mul,add_right_comm,period_shift h l,shift_add,add_assoc]

theorem edge_window (q : Bounds a u t) (hx : Periodic (d*N) x) (hy : Periodic (d*N) y)
    (e : SameAt (a+d) (shift d (rep i)) x y) (b : Bool) {z : Site} (hz : z ∈ box 1) :
    edgeValues d x u t (b,i + reduce N z) = edgeValues d y u t (b,i + reduce N z) := by
  have m : Depends a (if b then u else t) := by split <;> first | exact q.1 | exact q.2
  apply m
  intro k hk
  change x (shift d (rep (i + reduce N z)) + k) = y (shift d (rep (i + reduce N z)) + k)
  rw [coarse_offset hx,coarse_offset hy]
  apply e
  rw [add_comm (shift d z)]
  simpa only [mul_one] using translated_mem_box (q := d) hk hz

theorem incidence_window (q : Bounds a u t) (hx : Periodic (d*N) x) (hy : Periodic (d*N) y)
    (e : SameAt (a+d) (shift d (rep i)) x y) :
    incidence (X N) (Y N) (edgeValues d x u t) i =
      incidence (X N) (Y N) (edgeValues d y u t) i := by
  have k := edge_window q hx hy e
  have v (b) : edgeValues d x u t (b,i) = edgeValues d y u t (b,i) := by
    simpa using k b (z := 0) (by simp [mem_box])
  simp only [incidence,E,Texture.N,X,Y]
  rw [v,v,k false (z := ey) (by simp [ey,mem_box]),k true (z := ex) (by simp [ex,mem_box])]

theorem correction_window (q : Bounds a u t) (hx : Periodic (d*N) x) (hy : Periodic (d*N) y)
    (F : Edge (Square N) → U) (l : List (Edge (Square N))) (j : Edge (Square N))
    (e : SameAt (a+d) (shift d (rep j.2)) x y) :
    SignWord.corrected (form (X N) (Y N)) F l j (edgeValues d x u t) =
    SignWord.corrected (form (X N) (Y N)) F l j (edgeValues d y u t) := by
  obtain ⟨r,i⟩ := j
  have h := edge_window (i := i) q hx hy e
  have v (b) : edgeValues d x u t (b,i) = edgeValues d y u t (b,i) := by
    simpa using h b (z := 0) (by simp [mem_box])
  refine corrected_congr _ _ (v r) ?_
  intro a b he
  have h₁ (k : Bool) : a (k,i) = b (k,i) := he _ (v k)
  have h₂ : a (false,i+Y N) = b (false,i+Y N) :=
    he _ (h false (z := ey) (by simp [ey,mem_box]))
  have h₃ (k : Bool) : a (k,i-X N) = b (k,i-X N) := by
    simpa only [map_neg,sub_eq_add_neg,X] using he _ (h k (z := -ex) (by simp [ex,mem_box]))
  have h₄ : a (false,i-X N+Y N) = b (false,i-X N+Y N) := by
    simpa only [map_add,map_neg,sub_eq_add_neg,add_assoc,X,Y] using
      he _ (h false (z := -ex+ey) (by simp [ex,ey,mem_box]))
  rw [form_atom,form_atom]
  simp only [row,E,Texture.N,h₁,h₂,h₃,h₄]

end Onsiteability.Face
