import Onsiteability.SelectionSchedule

/-!
# Two orientation colors and one periodic window coloring

The control system only has to distinguish one-site label changes
and commute with physical even operations.
-/

noncomputable section
namespace Onsiteability.Face
open SignWord

def colors (r : ℕ) := (Finset.univ : Finset Bool) ×ˢ box r
def layers (r : ℕ) := 2 * coloringBound r
def key (r : ℕ) (dir : Bool) (x : Site) := (dir,wrap (2*r+1) x)

theorem key_mem (r : ℕ) (dir : Bool) (x : Site) : key r dir x ∈ colors r :=
  Finset.mem_product.mpr ⟨Finset.mem_univ _,wrap_mem (by omega : 0 < 2*r+1) _⟩

theorem colors_card (r : ℕ) : (colors r).card ≤ layers r := by
  simp only [colors,Finset.card_product,Finset.card_univ,Fintype.card_bool,layers]
  exact Nat.mul_le_mul_left _ (le_max_right _ _)

theorem window_valid {L : ℕ} (p : 0 < L) (r : ℕ) (x : Site) :
    (window L r x).Nonempty ∧ (window L r x : Set Site) ⊆ torus L ∧
    Small L (layers r) (window L r x) := by
  have v : 2*r ≤ layers r :=
    (le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  exact ⟨window_nonempty ..,Finset.coe_subset.mpr (window_subset p _ _),
    fun a ha b hb ↦ (window_small _ _ _ _ ha _ hb).widen v⟩

variable {ι B I : Type} [Fintype I] {net t : Site → Region}
  {s L M r a : ℕ} {P : Readout B I net L s M r}

def Reader (t : Site → Region) (P : Readout B I net L s M r) : Prop :=
  (∀ x ∈ torus L, t x ≤ net x) ∧
  ∀ j u, LocalEven ((torus L).sup t) u → Commute u.val (P.P j)

theorem detectable (P : Readout B I net L s M r) {f : I → U} {x : Site}
    (h : ∀ j k, SameAt a x (P.label j) (P.label k) → f j = f k) :
    P.toResolution.distinguishes f ((window L (r+s*a) (shift s x)).sup net) := by
  intro j k e
  have p : ∃ z ∈ box a, P.label j (x+z) ≠ P.label k (x+z) := by
    by_contra! m
    exact e (h j k m)
  obtain ⟨z,hz,u⟩ := p
  obtain ⟨Z,m,w⟩ := P.test _ j k u
  rw [shift_add] at m
  exact ⟨Z,localAlg_mono (Finset.sup_mono (window_enlarge hz _ _ _)) m,w⟩

def SeparateCenters (L s : ℕ) (center : ι → Site) (dir : ι → Bool) :=
  ∀ i j, i ≠ j → dir i = dir j → wrap L (shift s (center i)) ≠ wrap L (shift s (center j))

theorem SeparateCenters.apart {center : ι → Site} {dir : ι → Bool} (h : SeparateCenters L s center dir)
    {w : ℕ} (c : 2*w+1 ∣ L) (i j : ι) (e : i ≠ j)
    (m : key w (dir i) (shift s (center i)) = key w (dir j) (shift s (center j))) :
    Disjoint (window L w (shift s (center i))) (window L w (shift s (center j))) :=
  window_disjoint c (h i j e (congrArg Prod.fst m)) (congrArg Prod.snd m)

theorem Reader.schedule [Fintype ι] {center : ι → Site} {dir : ι → Bool}
    {K : ι → Region} (p : Reader t P) (pos : 0 < L) (period : 2*(r+s*a)+1 ∣ L)
    (sep : SeparateCenters L s center dir)
    (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (sub : ∀ i, K i ≤ (window L (r+s*a) (shift s (center i))).sup t)
    (u : ι → I → U) (m : ∀ i j, LocalEven (K i) (u i j))
    (q : ∀ i j k, SameAt a (center i) (P.label j) (P.label k) → u i j = u i k) :
    ∃ C, ValidCircuit net (torus L) L (layers (r+s*a)) C ∧
      ∀ j, OnColumn (P.P j) (value C) (Parallel.over Finset.univ fun i ↦ u i j) := by
  let w := r+s*a
  let g := fun i ↦ window L w (shift s (center i))
  have y (i) : g i ⊆ torus L := window_subset pos _ _
  refine schedule_selection (colors w) (fun i ↦ key w (dir i) (shift s (center i)))
    (fun _ ↦ key_mem ..) (colors_card _) g (fun i ↦ window_valid pos w _)
    (sep.apart period) P.toResolution u d m ?_ ?_ (fun i ↦ detectable P (q i))
  · exact fun i ↦ (sub i).trans (Finset.sup_mono_fun fun x hx ↦ p.1 x (y i hx))
  exact fun i j k ↦ p.2 _ _ ((m i j).mono ((sub i).trans (Finset.sup_mono (y i))))

end Onsiteability.Face
