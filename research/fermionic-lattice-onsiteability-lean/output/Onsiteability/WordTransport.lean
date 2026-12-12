import Onsiteability.WordTrim

/-! # Exact transport of the retained signed factors between two volumes -/

noncomputable section
namespace Onsiteability.SignWord
open Density.Texture

variable {ι κ τ : Type} [DecidableEq ι] [DecidableEq κ]
  {K : Form ι} {H : Form κ} {u : ι → U} {v : κ → U}
  {s : τ → ι} {t : τ → κ} {w : U} {l : List τ}
  {a : ι → F₂} {b : κ → F₂} {E : ι → κ → Prop}

def RowLink (E : ι → κ → Prop) (K : Form ι) (H : Form κ) (u : ι → U) (v : κ → U)
    (w : U) (i : ι) (j : κ) : Prop :=
  E i j ∧ (∀ x y, E x y → (x = i ↔ y = j)) ∧ act w (u i) = v j ∧
    ∀ a b, (∀ x y, E x y → a x = b y) → K (atom i) a = H (atom j) b

theorem RowLink.update {i : ι} {j : κ} (h : RowLink E K H u v w i j)
    (p : ∀ x y, E x y → a x = b y) :
    ∀ x y, E x y → Function.update a i 0 x = Function.update b j 0 y := by
  intro x y k
  by_cases e : x = i
  · rw [e,(h.2.1 x y k).mp e,Function.update_self,Function.update_self]
  rw [Function.update_of_ne e,Function.update_of_ne (mt (h.2.1 x y k).mpr e),p x y k]

theorem RowLink.front_eq {i : ι} {j : κ} (h : RowLink E K H u v w i j)
    (p : ∀ x y, E x y → a x = b y) :
    act w (front K u a i) = front H v b j := by
  have r := h.2.2.2 _ _ (h.update p)
  rw [front,front,act_mul,Pentagon.act_comm (sg_comm _ _).symm,
    OddEndpoint.power_act,h.2.2.1,p i j h.1]
  rcases cases_bit (b j) with e|e
  · simp [e]
  · rw [e]
    exact congrArg (fun z ↦ sg z * v j) r

theorem scan_eq (h : ∀ i ∈ l, RowLink E K H u v w (s i) (t i))
    (p : ∀ x y, E x y → a x = b y) :
    act w (scan K u (l.map s) a) = scan H v (l.map t) b := by
  induction l generalizing a b with
  | nil => exact act_one _
  | cons i l ih =>
    have k := h i (List.mem_cons_self ..)
    rw [List.map_cons,List.map_cons,scan,scan,act_mul,k.front_eq p,
      ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) (k.update p)]

variable [Fintype ι] [Fintype κ]

theorem trim_eq {A B : U} {a' : ι → F₂} {b' : κ → F₂}
    (f : Relations K u) (g : Relations H v)
    (r : ∀ i ∈ l, RowLink E K H u v w (s i) (t i))
    (p : ∀ x y, E x y → a x = b y) (q : ∀ x y, E x y → a' x = b' y)
    (i : ∀ x, x ∉ l.map s → a x = a' x ∧ (a x ≠ 0 → Commute (u x) A))
    (j : ∀ y, y ∉ l.map t → b y = b' y ∧ (b y ≠ 0 → Commute (v y) B))
    (y : act w A = B) :
    act w (product K u a * A * (product K u a')⁻¹) =
      product H v b * B * (product H v b')⁻¹ := by
  rw [f.trim _ _ _ i,g.trim _ _ _ j,act_mul,act_mul,Pentagon.act_inv,scan_eq r p,scan_eq r q,y]

end Onsiteability.SignWord
