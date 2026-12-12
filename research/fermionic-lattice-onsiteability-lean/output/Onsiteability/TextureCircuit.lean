import Onsiteability.RowLocal

/-!
# Uniform corrected Majorana circuit on the physical torus

Use two orientations and the centered window coloring already used by the
scalar gate schedule. The volume can be any compatible multiple of the
stated color period. A single schedule works on all classical sectors.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density Density.Texture

variable {n s r : ℕ} [NeZero n] {net : Site → Region} {f : Square n → Address}

/-- Each mode can be found near its own coarse cell anchor. -/
def Placed (net : Site → Region) (s r : ℕ) (f : Square n → Address) : Prop :=
  ∀ v, f v ∈ ((window (s*n) r (shift s (rep v))).sup net).1

def patch (s r : ℕ) (i : Edge (Square n)) : Finset Site :=
  window (s*n) (r+s*2) (shift s (rep i.2))

def depth (s r : ℕ) := 2 * coloringBound (r+s*2)

def colors (s r : ℕ) : Finset (Bool × Site) := Finset.univ ×ˢ box (r+s*2)

def color (s r : ℕ) (i : Edge (Square n)) : Bool × Site :=
  (i.1,wrap (2*(r+s*2)+1) (shift s (rep i.2)))

theorem Placed.offset (h : Placed net s r f) {z : Site} (hz : z ∈ box 2) (v : Square n) :
    f (v + reduce n z) ∈ ((window (s*n) (r+s*2) (shift s (rep v))).sup net).1 := by
  have hm := h (v + reduce n z)
  rw [window_shift,shift_add] at hm
  have he := Finset.sup_mono (f := net) (window_enlarge (a := r) hz (s*n) s (shift s (rep v)))
  exact he.1 hm

theorem placed_gate (hs : 0 < s) (h : Placed net s r f) (i : Edge (Square n)) :
    Gate.Valid ⟨patch s r i,gate (X n) (Y n) f i⟩ net (torus (s*n)) (s*n) (depth s r) := by
  have hs' := Nat.mul_pos hs (NeZero.pos n)
  have hr : 2*(r+s*2) ≤ depth s r :=
    (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  refine ⟨window_nonempty _ _ _,Finset.coe_subset.mpr (window_subset hs' _ _),?_,?_⟩
  · intro x hx y hy
    obtain ⟨k,h₁,h₂⟩ := window_small _ _ _ _ hx _ hy
    exact ⟨k,h₁.trans hr,h₂.trans hr⟩
  · apply pair_local
    · simpa [patch] using h.offset (z := 0) (by simp [mem_box]) i.2
    · cases e : i.1
      · simpa only [map_neg,sub_eq_add_neg,Bool.false_eq_true,↓reduceIte,Y,patch] using
          h.offset (z := -ey) (by simp [mem_box,ey]) i.2
      · simpa only [map_neg,sub_eq_add_neg,↓reduceIte,X,patch] using
          h.offset (z := -ex) (by simp [mem_box,ex]) i.2

theorem color_separates (hs : 0 < s) (hp : 2*(r+s*2)+1 ∣ s*n)
    (i j : Edge (Square n)) (hne : i ≠ j) (he : color s r i = color s r j) :
    Disjoint (patch s r i) (patch s r j) := by
  have h₁ : i.1 = j.1 := congrArg (fun z : Bool × Site ↦ z.1) he
  have h₂ : i.2 ≠ j.2 := fun h ↦ hne (Prod.ext h₁ h)
  exact window_disjoint hp ((anchor_injective hs).ne h₂) (congrArg Prod.snd he)

variable {L B I : Type} [Fintype I] [Group B] (q : L → B) (χ : B → B → Bit)

/-- All sectors use exactly the same even circuit with the same scalar signs. -/
theorem circuit (p : Readout L I net (s*n) s n r) (hs : 0 < s) (hn : 2 ≤ n)
    (hp : 2*(r+s*2)+1 ∣ s*n) (hf : Function.Injective f) (hm : Placed net s r f)
    (hc : ∀ v j, Commute (majorana (f v)).val (p.P j)) :
    ∃ C, ValidCircuit net (torus (s*n)) (s*n) (depth s r) C ∧
      ∀ j, OnColumn (p.P j) (value C)
        (unit (X n) (Y n) f (assignment q χ (p.label j))) := by
  have hk (i : Edge (Square n)) : color s r i ∈ colors s r :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _,wrap_mem (by omega : 0 < 2*(r+s*2)+1) _⟩
  have hb : (colors s r).card ≤ depth s r := by
    simp only [colors,Finset.card_product,Finset.card_univ,Fintype.card_bool,depth]
    exact Nat.mul_le_mul_left _ (le_max_right _ _)
  obtain ⟨hx,hy,_⟩ := axes hn
  exact schedule_word _ _ hk hb (patch s r) (placed_gate hs hm) (color_separates hs hp)
    (gate_relations hf hx hy) p.toResolution (fun j ↦ assignment q χ (p.label j))
    (fun i j ↦ (hc _ j).mul_left (hc _ j)) (corrected_detectable q χ p _)

end Onsiteability.Texture
