import Onsiteability.EdgeWiring

/-! # Addition of degrees under the actual half-plane and quarter-arc cuts -/

noncomputable section
namespace Onsiteability.Plaquette
open Density Density.Texture
open Onsiteability.Texture (Square Edge Edges rep reduce incidence X Y)
open scoped Classical
variable {N d k l : ℕ} [NeZero N] {z x i : Site} {M : Mask}
  {f g : Site → F₂}
variable {B : Type} [Group B] {u t : B → Bits B} {c : B → B → Bits B}
  {w : Config B} {a : Bits B}

def bottom (z : Site) : Bool := east z && decide (z.2 ≤ 0)
def top (z : Site) : Bool := east z && decide (0 < z.2)
def backHalf (z : Site) : Bool := !east z

omit [NeZero N] [Group B] in
theorem arc_split {J H : Mask}
    (s : ∀ i, M i = (J i || H i)) (a₀ : ∀ i, J i = true → H i = false)
    (F : Mask) (d : ℕ) (w : Config B) (u : Bits B) :
    arcValue F M d w u = arcValue F J d w u + arcValue F H d w u := by
  have e (f : Site → F₂) (i : Site) : clip M f i = clip J f i + clip H f i := by
    by_cases h : J i = true
    · simp [clip,keep,s i,h,a₀ i h]
    simp [clip,keep,s i,h]
  funext i
  change current F M (sample d w u) i = current F J (sample d w u) i + current F H (sample d w u) i
  simp only [current,boundary,diff,e]
  abel

omit [NeZero N] [Group B] in
theorem two_arcs (F : Mask) (d : ℕ) (w : Config B) (u : Bits B) :
    arcValue F east d w u = arcValue F bottom d w u + arcValue F top d w u := by
  apply arc_split
  · intro i
    rcases le_or_gt i.2 0 with h|h
    · simp [bottom,top,h,not_lt.mpr h]
    simp [bottom,top,h,not_le.mpr h]
  intro i j
  have k := of_decide_eq_true (Bool.and_eq_true_iff.mp j).2
  simp [top,not_lt.mpr k]

omit [NeZero N] [Group B] in
theorem whole_arc (F : Mask) (d : ℕ) (w : Config B) (u : Bits B) :
    arcValue F (fun _ ↦ true) d w u = arcValue F backHalf d w u + arcValue F east d w u := by
  apply arc_split <;> intro i <;> cases e : east i <;> simp [backHalf,e]

omit [NeZero N] in
theorem disk_coboundary {e : B → Bits B} (h : Degree.BlockLift d e u t c)
    (F : Mask) (x : Config B) (g k : B) :
    diskValue F d u t g (g⁻¹ • x) + diskValue F d u t k (k⁻¹ • g⁻¹ • x) +
      diskValue F d u t (g*k) ((g*k)⁻¹ • x) =
      arcValue F (fun _ ↦ true) d ((g*k)⁻¹ • x) (c g k) := by
  have a := defect_current h F ((g*k)⁻¹ • x) g k
  rw [show k • (g*k)⁻¹ • x = g⁻¹ • x by rw [mul_inv_rev,mul_smul,smul_inv_smul]] at a
  rw [← a,← mul_smul,← mul_inv_rev]
  funext i
  simp only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg,neg_bit]
  abel

end Onsiteability.Plaquette
