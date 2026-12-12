import Onsiteability.ShiftTable
import Onsiteability.SquareTable
import Onsiteability.IntervalRetain

/-!
# Place the two inputs to the face correction in one frame

The table from the physical cutoff and the shift on the outermost row
are measured on different factors. Both are now measured in the actual
enlarged algebra on one wider frame, at one common scale.
-/

noncomputable section
namespace Onsiteability
namespace CircleNet

def Reads (s : CircleNet) (u : U) (w : ℝ) (a : ℚ) : Prop :=
  LocalEven s.whole u ∧ s.Range u w ∧ ∀ x, s.flow u w x = a

variable {s z : CircleNet} {u : U} {w W : ℝ} {a : ℚ}

theorem Reads.extend (h : s.Reads u w a) (k : z.Range u W) (hw : 0 ≤ w) (le : w ≤ W)
    (p : 16*W ≤ s.period) (q : 16*W ≤ z.period) (sub : s.active ⊆ z.active)
    (inc : ∀ i, s.n i ≤ z.n i) (c : ∀ i j, s.lift i j = z.lift i j) : z.Reads u W a := by
  refine ⟨h.1.mono ((Finset.sup_mono sub).trans (Finset.sup_mono_fun fun i _ ↦ inc i)),
    k,fun x ↦ ?_⟩
  rw [(h.2.1.widen le).subnet k h.1 (hw.trans le) p q sub inc c,
    h.2.1.scale hw le (by linarith),h.2.2]

end CircleNet
namespace Tangent

def width (r : ℕ) := buffer (r+1) / 10

theorem width_low (r : ℕ) : 24 ≤ width r := by
  unfold width buffer
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem width_old (r : ℕ) : buffer r / 10 ≤ width r :=
  div_le_div_of_nonneg_right (buffer_mono (Nat.le_succ _)) (by norm_num)

variable {n r m D : ℕ} {t : Site → Region} {pn : 0 < n} {u : U} {a : ℚ}

theorem width_room (hn : threshold (bufferNat (r+1)) ≤ n) :
    800*width r ≤ (disk n).circumference := by
  unfold width
  linarith [(large_disk hn).long]

theorem width_physical (e : 3*m*(3*m) ≤ r) : 8*(↑(3*(m*m):ℕ):ℝ) ≤ width r := by
  have l : 3*(m*m) ≤ r := by nlinarith
  have h : (↑(3*(m*m):ℕ):ℝ) ≤ r := by exact_mod_cast l
  unfold width buffer
  push_cast
  push_cast at h
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem common_reading {j k : ℕ} {b : Site → Region} {w : ℝ}
    (hb : Geometric b) (ht : Geometric t) (le : ∀ i, b i ≤ t i)
    (hn : threshold (bufferNat (r+1)) ≤ n) (hk : k ≤ r+1)
    (z : (belt n k hb pn).Reads u w a) (v : Bidirectional b (square n) j u)
    (hw : 0 ≤ w) (e : w ≤ width r) (jv : 8*(j:ℝ) ≤ width r) :
    (belt n (r+1) ht pn).Reads u (width r) a := by
  have sub : frame n k ⊆ frame n (r+1) := frame_mono hk
  have p : 16*width r ≤ (disk n).circumference := by linarith [width_room hn,width_low r]
  have l : LocalEven ((frame n (r+1)).sup t) u :=
    z.1.mono ((Finset.sup_mono sub).trans (Finset.sup_mono_fun fun i _ ↦ le i))
  have g := on_belt ht pn (enough hn).2 l (v.extend hb ht le (Finset.Subset.refl _)) jv
  exact z.extend g hw e p p sub le (fun _ _ ↦ rfl)

theorem RimRealizes.common (h : RimRealizes (Carrier.geometric D) pn 3 u a)
    (hn : threshold (bufferNat (r+1)) ≤ n) (c : Cell) :
    (belt n (r+1) (c.geometric.join (Carrier.geometric D)) pn).Reads u (width r) a := by
  have g := Carrier.geometric D
  have v := h.1.extend g g (fun _ ↦ le_rfl) (show rim n ⊆ square n from Finset.sdiff_subset)
  have low : 8*↑(3:ℕ) ≤ width r := by norm_num; exact width_low r
  exact common_reading g _ (fun _ ↦ le_sup_right) hn (by omega : 1 ≤ r+1)
    ⟨h.1.localEven,h.2⟩ v (by norm_num) low low

theorem physical_reading {c : Cell} (ht : Geometric t) (hn : threshold (bufferNat (r+1)) ≤ n)
    (e : 3*m*(3*m) ≤ r) (z : (boundary n r c pn).Reads u (buffer r/10) a)
    (v : Bidirectional c.net (square n) (3*(m*m)) u) :
    (belt n (r+1) (c.geometric.join ht) pn).Reads u (width r) a :=
  common_reading c.geometric _ (fun _ ↦ le_sup_left) hn (Nat.le_succ r) z v
    (div_nonneg (buffer_pos r).le (by norm_num)) (width_old r) (width_physical e)

end Tangent
end Onsiteability
