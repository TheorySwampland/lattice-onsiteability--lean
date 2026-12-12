import Onsiteability.Adjoint

/-!
# Strict propagation for a disk restriction

Shirley–Zhang–Ji–Levin 2507.21267v1, main.tex lines 134, 151 and 170 allow
a change of restriction by a boundary QCA. Chavda–Kobayashi §5.1 uses the
fermionic version. The input remains a periodic circuit. The *restriction*
is a finite even unitary acting identically on every unused register with
a uniform propagation radius in both directions. The finite support clause
excludes operators acting only on a tail sector of the ambient representation.
-/

noncomputable section
namespace Onsiteability

/-- Every address lies at a site satisfying `p`. -/
def Located (p : Site → Prop) (R : Region) : Prop :=
  (∀ a ∈ R.1, p a.1) ∧ (∀ a ∈ R.2, p a.1)

/-- The site coordinate of every register is its actual physical site. -/
def Geometric (net : Site → Region) : Prop := ∀ x, Located (· = x) (net x)

/-- Exact support of the action of an even finite unitary, tested on every
external operator. The auxiliary carrier `T` is only a finite presentation.
The action fixes the entire complement of `R`, including odd operators. -/
def Supported (R : Region) (u : U) : Prop :=
  (∃ T, LocalEven T u) ∧ ∀ S, Separate R S → ∀ X ∈ localAlg S, conjugate u X = X

/-- Strict propagation, with no tails. The bound is in lattice units.
The region witnessing output support must use actual nearby addresses. -/
def Spreads (net : Site → Region) (A : Finset Site) (w : ℕ) (u : U) : Prop :=
  ∀ x ∈ A, ∀ X ∈ localAlg (net x),
    ∃ S : Region, Located (close w x) S ∧ conjugate u X ∈ localAlg S

/-- A uniformly local disk QCA. Squaring the common depth and range bound
gives a common propagation bound. -/
def DiskQCA (net : Site → Region) (A : Finset Site) (r : ℕ) (u : U) : Prop :=
  Supported (A.sup net) u ∧ Spreads net A (r*r) u ∧ Spreads net A (r*r) u⁻¹

theorem LocalEven.supported {R : Region} {u : U} (h : LocalEven R u) : Supported R u :=
  ⟨⟨R, h⟩, fun _ hs _ hx ↦ h.fixes hs hx⟩

theorem Located.sup {p : Site → Prop} {R S : Region}
    (h : Located p R) (k : Located p S) : Located p (R ⊔ S) :=
  ⟨fun a ha ↦ (Finset.mem_union.mp ha).elim (h.1 a) (k.1 a),
   fun a ha ↦ (Finset.mem_union.mp ha).elim (h.2 a) (k.2 a)⟩

theorem located_bot (p : Site → Prop) : Located p ⊥ := by simp [Located]

theorem Device.located (d : Device) (x : Site) (i : ℕ) : Located (· = x) (d.region x i) := by
  constructor
  · intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    rfl
  · intro a ha
    rw [Finset.mem_singleton.mp ha]

theorem Cell.geometric (c : Cell) : Geometric c.net := fun x ↦ (c.device x).located x 0

theorem Geometric.separated {net : Site → Region} (h : Geometric net) : Separated net := by
  intro x y hxy
  rw [Prod.disjoint_iff]
  exact ⟨Finset.disjoint_left.mpr fun a hx hy ↦ hxy (((h x).1 a hx).symm.trans ((h y).1 a hy)),
    Finset.disjoint_left.mpr fun a hx hy ↦ hxy (((h x).2 a hx).symm.trans ((h y).2 a hy))⟩

theorem Geometric.located_sup {net : Site → Region} (h : Geometric net) {A : Finset Site}
    {p : Site → Prop} (ha : ∀ x ∈ A, p x) : Located p (A.sup net) := by
  refine Finset.sup_induction (p := Located p) (located_bot _) (fun _ hx _ hy ↦ hx.sup hy) ?_
  intro x hx
  exact ⟨fun a h' ↦ ((h x).1 a h').symm ▸ ha x hx,
    fun a h' ↦ ((h x).2 a h').symm ▸ ha x hx⟩

theorem Spreads.restrict {net small : Site → Region} {A : Finset Site} {w : ℕ} {u : U}
    (h : Spreads net A w u) (hm : ∀ x, small x ≤ net x) : Spreads small A w u :=
  fun x hx X hX ↦ h x hx X (localAlg_mono (hm x) hX)

theorem circuit_spread {net : Site → Region} (hn : Geometric net)
    {A : Finset Site} {r : ℕ} {C : Circuit} (hc : ValidCircuit net A 0 r C) :
    Spreads net A (r*r) (value C) := by
  classical
  intro x hx X hX
  let S := fun i : ℕ ↦ A.filter (close (i*r) x)
  have he : LightCone 0 r A A C.length S := by
    refine ⟨fun i _ ↦ Finset.filter_subset _ _, fun i hi ↦ ⟨?_, ?_⟩⟩
    · intro y hy
      obtain ⟨hy, h1, h2⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy, h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ i)),
        h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ i))⟩
    · intro y hy z hz hnear
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hy
      obtain ⟨t, ht⟩ := hnear
      have h' : close r y z := by simpa [shift, close] using ht
      obtain ⟨h3, h4⟩ := h'
      refine Finset.mem_filter.mpr ⟨hz, ?_⟩
      simp only [close, Nat.add_mul, Nat.one_mul]
      omega
  have hx0 : x ∈ S 0 := Finset.mem_filter.mpr ⟨hx, by simp [close]⟩
  have hv := circuit_lightCone hn.separated hc.2 he (localAlg_mono (Finset.le_sup hx0) hX)
  refine ⟨_, hn.located_sup ?_, hv.1⟩
  intro y hy
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hy
  exact ⟨h1.trans (Nat.mul_le_mul_right _ hc.1), h2.trans (Nat.mul_le_mul_right _ hc.1)⟩

theorem diskQCA_of_circuit {net : Site → Region} (hn : Geometric net)
    {A : Finset Site} {r : ℕ} {C : Circuit} (hc : ValidCircuit net A 0 r C) :
    DiskQCA net A r (value C) :=
  ⟨hc.local_value.supported, circuit_spread hn hc,
    adjCircuit_value C ▸ circuit_spread hn hc.adj⟩

end Onsiteability
