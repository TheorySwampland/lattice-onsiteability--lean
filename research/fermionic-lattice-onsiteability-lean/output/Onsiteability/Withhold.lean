import Onsiteability.Bare
import Onsiteability.Trim
import Onsiteability.Regular

/-!
# Extract the original index test from a spectator calculation

Strip the added fermion modes off the device list. The original disk
action then lies in the smaller algebra. Intersecting this support with
the full belt removes the identity factors from the first index test.
The later endpoint predicates are not used in this step.
-/

noncomputable section
namespace Onsiteability.Late

def boson (d : Cut) : Cut :=
  ⟨d.inside,fun i ↦ (d.pad i).map (fun u ↦ ⟨0,u.levels⟩)⟩

def fresh (d : Cut) (D : Disk) (r : ℕ) (i : Site) : Region :=
  if i ∈ d.belt D r then
    (d.pad i).elim ⊥ (fun u ↦ ((u.region i 1).1,∅)) else ⊥

variable {d : Cut} {D : Disk} {r : ℕ} (c : Cell)

theorem boson_resources (d : Cut) : After.Available true (boson d) := by
  intro i u h
  unfold boson at h
  cases h' : d.pad i <;> simp [h'] at h
  subst u
  exact ⟨rfl,rfl⟩

theorem boson_valid (h : d.Valid D r) : (boson d).Valid D r := by
  refine ⟨h.1,h.2.1,fun i hi u hu ↦ ?_⟩
  change (d.pad i).map _ = some u at hu
  cases h' : d.pad i with
  | none => simp [h'] at hu
  | some t =>
    simp [h'] at hu
    subst u
    apply le_trans _ (h.2.2 i hi t h')
    simp only [Device.dim,pow_zero,one_mul]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem boson_net (d : Cut) (D : Disk) (r : ℕ) :
    (boson d).net D r c = initial d D r c := by
  funext i
  have hm := (boson_resources d).modes D r c i
  refine Prod.ext hm ?_
  simp only [initial,Cut.net,show (boson d).belt D r = d.belt D r from rfl]
  by_cases hi : i ∈ d.belt D r <;> cases h : d.pad i <;>
    simp [hi,boson,h,Device.region]

theorem restore_net (d : Cut) (D : Disk) (r : ℕ) :
    d.net D r c = (boson d).net D r c ⊔ fresh d D r := by
  rw [boson_net c]
  funext i
  by_cases hi : i ∈ d.belt D r <;> cases h : d.pad i <;>
    simp [initial,Cut.net,fresh,hi,h]
  rfl

theorem fresh_geometric (d : Cut) (D : Disk) (r : ℕ) : Geometric (fresh d D r) := by
  intro i
  rw [fresh]
  split
  · cases h : d.pad i with
    | none => exact located_bot _
    | some u => exact ⟨(u.located i 1).1,fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  · exact located_bot _

theorem fresh_disjoint (d : Cut) (D : Disk) (r : ℕ) :
    Disjoint (d.inside.sup ((boson d).net D r c)) (d.inside.sup (fresh d D r)) := by
  rw [boson_net]
  refine Finset.disjoint_sup_left.mpr fun i _ ↦ Finset.disjoint_sup_right.mpr fun j _ ↦ ?_
  rw [fresh]
  split
  · cases h : d.pad j with
    | none => exact disjoint_bot_right
    | some u =>
      exact Prod.disjoint_iff.mpr ⟨(Prod.disjoint_iff.mp
        (Device.disjoint (x := i) (y := j) (i := 0) (j := 1)
          (c.device i) u (Or.inr (by decide)))).1,disjoint_bot_right⟩
  · exact disjoint_bot_right

def restore (h : d.Valid D r) : Collar (boson d) D r c where
  pad := d.pad
  add := fresh d D r
  valid := h
  net_eq := restore_net c d D r
  geometric := fresh_geometric d D r
  disjoint := fresh_disjoint c d D r

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {a : Restriction B} {F : Family G}

def original (a : Restriction B) : Restriction B := ⟨boson a.cut,a.disk,a.boundary⟩

theorem Agrees.original_agrees (h : Agrees a D r F s) : (original a).Agrees D r F s := by
  refine ⟨boson_valid h.1,fun g ↦ ⟨?_,(h.2 g).2⟩⟩
  change DiskQCA ((boson a.cut).net D r F.cell) a.cut.inside r (a.disk g)
  rw [boson_net]
  exact (h.2 g).1

theorem original_defect (s : Section e) (a : Restriction B) (F : Family G) (D : Disk)
    (r : ℕ) (g h : B) :
    (original a).omegaBoundary D r F s g h = omegaBoundary a F.cell s g h := by
  unfold Restriction.omegaBoundary
  rw [(show After.Available true (original a).cut from boson_resources a.cut).full_parity]
  rfl

/-- The full-index condition is already true on the initial network. -/
theorem initial_index (ha : Agrees a D r F s) (hb : BoundaryValid a D r F s) :
    After.Initial (original a) D r F s := by
  intro g h
  let d := (original a).cut
  let p := restore F.cell ha.1
  let R := d.inside.sup (d.net D r F.cell)
  have hd := ha.original_agrees
  have hl (b : B) : LocalEven R ((original a).disk b) := (hd.2 b).1.1.localEven
  have hu : LocalEven R ((original a).omegaBoundary D r F s g h) :=
    ((hl _).mul (hl _)).mul (((kernelRep_local R _).mul (hl _)).inv)
  obtain ⟨hi,hc,he⟩ := hb g h
  have ht := hc.local_value
  rw [he,← original_defect s a F D r] at ht
  rw [← original_defect s a F D r] at hi
  have hk : LocalEven (d.rim D r F.cell) ((original a).omegaBoundary D r F s g h) := by
    apply ht.trim (S := (a.cut.belt D r).sup p.add)
    · rw [restore_net F.cell,Finset.sup_sup]
      exact le_rfl
    · exact fun _ hx ↦ hu.fixes (Prod.disjoint_iff.mp
        (p.disjoint.mono_right (Finset.sup_mono Finset.inter_subset_left))) hx
  exact ⟨hk,(p.index hk).mp hi⟩

end Onsiteability.Late
