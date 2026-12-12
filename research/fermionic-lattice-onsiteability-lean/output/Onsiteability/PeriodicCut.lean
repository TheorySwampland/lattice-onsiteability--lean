import Onsiteability.Cone
import Onsiteability.Window

/-!
# Eventual equality of the exact finite cutoffs

The full list of translated gates retained in a fixed square stabilizes layer
by layer up to permutation. Validity implies that these permutations preserve
the ordered *unitary*, without any choice of a projective lift.
-/

noncomputable section
namespace Onsiteability

/-- Raw pair used by the specification before carrying a unitarity proof. -/
abbrev RawGate : Type := Finset Site × Op

/-- Underlying supported operator of a gate. -/
def gatePair (g : Gate) : RawGate := (g.support, g.op.val)

/-- One translate of a template in an ambient volume. -/
def place {c : Cell} (L : ℕ) (z : Site) (p : Pattern c) : RawGate :=
  let f := fun x ↦ wrap L (x + shift c.q z)
  (p.support.image f, p.formula.eval f)

/-- Selection on raw data. Valid gates always have nonempty supports. -/
def retained (D : Finset Site) (g : RawGate) : Bool :=
  decide (g.1.Nonempty ∧ g.1 ⊆ D)

/-- Raw layer after truncation. -/
def placed {c : Cell} (L : ℕ) (D : Finset Site) (l : List (Pattern c)) :
    List RawGate :=
  ((torus (L / c.q)).toList.flatMap (fun z ↦ l.map (place L z))).filter (retained D)

/-- A bounded list of templates fits in some common box. -/
def FitsBox {c : Cell} (r : Rule c) (a : ℕ) : Prop :=
  ∀ l ∈ r, ∀ p ∈ l, p.support ⊆ box a

theorem fitsBox_exists {c : Cell} (r : Rule c) : ∃ a, FitsBox r a := by
  classical
  obtain ⟨a, h⟩ := within_box (r.flatten.toFinset.biUnion Pattern.support)
  refine ⟨a, fun l hl p hp x hx ↦ h (Finset.mem_biUnion.mpr ⟨p, ?_, hx⟩)⟩
  exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨l, hl, hp⟩)

theorem place_stable {c : Cell} {p : Pattern c} {a m L : ℕ} {z : Site}
    (ha : p.support ⊆ box a) (hz : z ∈ box m) (hL : 2*(a+c.q*m) < L) :
    place L z p = place 0 z p := by
  have hm : ∀ x ∈ p.support, x + shift c.q z ∈ torus L :=
    fun x hx ↦ box_subset hL (translated_mem_box (ha hx) hz)
  unfold place
  simp only [wrap_zero]
  exact Prod.ext (Finset.image_congr fun x hx ↦ wrap_of_mem (hm x hx)) (p.no_wrap hm)

theorem flatMap_drop {α β : Type} (f : α → List β) (test : α → Bool) (l : List α)
    (h : ∀ x ∈ l, test x = false → f x = []) :
    l.flatMap f = (l.filter test).flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    cases he : test x with
    | true => simp [he, ht]
    | false => simp [he, h x (List.mem_cons_self ..) he, ht]

/-- Enough room for both the selected origins and the supports at those origins. -/
def Room (q a k L : ℕ) : Prop :=
  2*(k+a) < L / q ∧ 2*(a + q*(k+a)) < L ∧ q ∣ L

theorem space_for (q a k : ℕ) (hq : 0 < q) : ∃ N, ∀ L, Compatible q N L → Room q a k L := by
  refine ⟨max ((2*(k+a)+1)*q) (2*(a + q*(k+a))+1), fun L h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp h.2.1
  exact ⟨(Nat.le_div_iff_mul_le hq).mpr h1, h2, h.2.2⟩

theorem retained_origin {c : Cell} {p : Pattern c} {L a k : ℕ} {z : Site}
    (h : Room c.q a k L) (ha : p.support ⊆ box a) (hz : z ∈ torus (L/c.q))
    (hr : retained (box k) (place L z p) = true) : z ∈ box (k+a) := by
  have hr' := of_decide_eq_true hr
  obtain ⟨y, hy⟩ := hr'.1
  have hy' := hr'.2 hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  apply anchor_bound c.positive h.1 (ha hx) hz
  rw [Nat.mul_div_cancel' h.2.2]
  exact hy'

theorem placed_perm {c : Cell} {l : List (Pattern c)} {L a k : ℕ}
    (h : Room c.q a k L) (ha : ∀ p ∈ l, p.support ⊆ box a) :
    (placed L (box k) l).Perm
      ((box (k+a)).toList.flatMap fun z ↦ (l.map (place 0 z)).filter (retained (box k))) := by
  let f := fun z ↦ (l.map (place L z)).filter (retained (box k))
  let test := fun z ↦ decide (z ∈ box (k+a))
  let xs := (torus (L/c.q)).toList
  have he : ∀ z ∈ xs, test z = false → f z = [] := by
    intro z hz ht
    refine List.filter_eq_nil_iff.mpr fun u hu hu' ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    have hm := retained_origin h (ha p hp) (Finset.mem_toList.mp hz) hu'
    simp [test, hm] at ht
  have hp : (xs.filter test).Perm (box (k+a)).toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
      (Finset.nodup_toList _)).mpr
    intro z
    simp only [test, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
    exact ⟨And.right, fun hz ↦ ⟨box_subset h.1 hz, hz⟩⟩
  have hf : (box (k+a)).toList.flatMap f =
      (box (k+a)).toList.flatMap (fun z ↦ (l.map (place 0 z)).filter (retained (box k))) := by
    apply congrArg List.flatten <| List.map_congr_left ?_
    intro z hz
    exact congrArg (List.filter (retained (box k))) (List.map_congr_left fun p hp ↦
      place_stable (ha p hp) (Finset.mem_toList.mp hz) h.2.1)
  rw [placed, List.filter_flatMap, ← hf]
  change (xs.flatMap f).Perm _
  rw [flatMap_drop f test xs he]
  exact hp.flatMap_right f

end Onsiteability
