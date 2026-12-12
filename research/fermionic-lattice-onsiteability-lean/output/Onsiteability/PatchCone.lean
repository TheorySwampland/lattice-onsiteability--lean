import Onsiteability.SpreadProduct

/-!
# A belt circuit acting on operators in the larger disk

After a disk conjugation the input can have sites outside the belt.
The truncation still agrees if the portion of the cone on the belt
stays inside the interval.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {n : Site → Region} {A S T X Y : Finset Site} {L r j k : ℕ} {C : Circuit}

theorem ValidCircuit.cutoff_eq (h : ValidCircuit n S L r C)
    (eq : ∀ x ∈ S, x ∈ X ↔ x ∈ Y) : cutoff X C = cutoff Y C := by
  apply List.map_congr_left
  intro l hl
  apply List.filter_congr
  intro g hg
  have sub : g.support ⊆ S := Finset.coe_subset.mp ((h.2 l hl).2 g hg).2.1
  have h' : g.support ⊆ X ↔ g.support ⊆ Y :=
    ⟨fun u x hx ↦ (eq _ (sub hx)).mp (u hx),fun v x hx ↦ (eq _ (sub hx)).mpr (v hx)⟩
  simp [h']

/-- Sites of A within j lattice steps of the input S. -/
def patch (A S : Finset Site) (j : ℕ) : Finset Site :=
  A.filter fun y ↦ ∃ x ∈ S, close j x y

theorem mem_patch {y : Site} :
    y ∈ patch A S j ↔ y ∈ A ∧ ∃ x ∈ S, close j x y := Finset.mem_filter

theorem patch_mono (h : j ≤ k) : patch A S j ⊆ patch A S k := by
  intro y hy
  obtain ⟨a,x,b,hx⟩ := mem_patch.mp hy
  exact mem_patch.mpr ⟨a,x,b,hx.1.trans h,hx.2.trans h⟩

theorem patch_step (t : T ⊆ A) : Surrounds 0 r T (patch A S j) (patch A S (j+r)) := by
  intro x hx y hy near
  obtain ⟨_,z,hz,h⟩ := mem_patch.mp hx
  obtain ⟨i,hi⟩ := near
  rw [show shift 0 i = 0 by simp [shift],add_zero] at hi
  exact mem_patch.mpr ⟨t hy,z,hz,close_add h hi⟩

theorem Spreads.patch {u : U} (h : Spreads n A j u) (g : Geometric n)
    (hu : LocalEven (A.sup n) u) (hs : S ⊆ A) :
    Carries u (S.sup n) ((Onsiteability.patch A S j).sup n) := by
  have k (x : Site) (hx : x ∈ S) : Carries u (n x) ((Onsiteability.patch A S j).sup n) := by
    have d : A.filter (close j x) ⊆ Onsiteability.patch A S j := by
      intro y hy
      obtain ⟨a,c⟩ := Finset.mem_filter.mp hy
      exact mem_patch.mpr ⟨a,x,hx,c⟩
    exact fun Y hY ↦ localAlg_mono (Finset.sup_mono d) (h.nearby g hu (hs hx) Y hY)
  intro Y hY
  exact localAlg_mono (Finset.sup_le fun _ _ ↦ le_rfl) (Carries.aggregate
    (A := S) (n := n) (t := fun _ ↦ (Onsiteability.patch A S j).sup n) k Y hY)

theorem ValidCircuit.patch (h : ValidCircuit n T 0 r C) (g : Separated n)
    (t : T ⊆ A) (d : ∀ x ∈ Onsiteability.patch A S (j+r*r), x ∈ T → x ∈ X)
    {Z : Op} (hz : Z ∈ localAlg ((Onsiteability.patch A S j).sup n)) :
    conjugate (value C) Z ∈ localAlg ((Onsiteability.patch A S (j+r*r)).sup n) ∧
    conjugate (value C) Z = conjugate (value (cutoff X C)) Z := by
  let f := fun i ↦ Onsiteability.patch A S (j+i*r)
  let U := X ∪ (A \ T)
  have eq : cutoff U C = cutoff X C := h.cutoff_eq fun x hx ↦ by simp [U,hx]
  have cone : LightCone 0 r T U C.length f := by
    constructor
    · intro i hi x hx
      by_cases a : x ∈ T
      · exact Finset.mem_union_left _ (d _ (patch_mono
          (Nat.add_le_add_left (Nat.mul_le_mul_right r (hi.trans h.1)) _) hx) a)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(mem_patch.mp hx).1,a⟩)
    · intro i _
      simp only [f,Nat.add_mul,one_mul,← Nat.add_assoc]
      exact ⟨patch_mono (Nat.le_add_right ..),patch_step t⟩
  have hz' : Z ∈ localAlg ((f 0).sup n) := by simpa [f] using hz
  obtain ⟨loc,e⟩ := circuit_lightCone g h.2 cone hz'
  rw [eq] at e
  exact ⟨localAlg_mono (Finset.sup_mono (patch_mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right r h.1) _))) loc,e⟩

end Onsiteability
