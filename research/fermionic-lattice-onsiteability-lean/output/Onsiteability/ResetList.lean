import Onsiteability.ResetWindow

/-! # Common enumeration of the retained coarse cells on two tori -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Texture

variable {M N s r t a : ℕ} [NeZero M] [NeZero N] {i : Square M} {j : Square N}
  {α I J : Type} [Fintype α] {net : Site → Region}

abbrev Offsets (r : ℕ) (α : Type) := ↥(box r) × α

def index (e : Square N × α ≃ J) (j : Square N) (x : Offsets r α) :=
  e (j + reduce N x.1.val,x.2)

def offsets (r : ℕ) (α : Type) [Fintype α] := (Finset.univ : Finset (Offsets r α)).toList

def entries (e : Square N × α ≃ J) (j : Square N) (r : ℕ) := (offsets r α).map (index e j)

variable {e : Square N × α ≃ J}

omit [NeZero N] [Fintype α] in
theorem index_inj (e : Square N × α ≃ J) (j : Square N) (p : 2*r < N) :
    Function.Injective (index e j (r := r)) := by
  intro x y h
  have k := e.injective h
  exact Prod.ext (Subtype.ext (rep_unique p x.1.property y.1.property
    (add_left_cancel (congrArg Prod.fst k)))) (Prod.mk.inj k).2

omit [NeZero N] in
theorem entries_nodup (e : Square N × α ≃ J) (j : Square N) (p : 2*r < N) :
    (entries e j r).Nodup :=
  (Finset.nodup_toList _).map (index_inj _ _ p)

omit [NeZero N] in
theorem entry_iff {u : J} :
    u ∈ entries e j r ↔ (e.symm u).1 ∈ near N r j := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    rw [index,Equiv.symm_apply_apply]
    exact Finset.mem_image.mpr ⟨_,x.1.property,rfl⟩
  intro h
  obtain ⟨z,hz,m⟩ := Finset.mem_image.mp h
  refine List.mem_map.mpr ⟨(⟨z,hz⟩,(e.symm u).2),by simp [offsets],?_⟩
  change e (j + reduce N z, _) = u
  rw [m,Prod.mk.eta,Equiv.apply_symm_apply]

def BoundedLayer (net : Site → Region) (s : ℕ) (e : Square N × α ≃ J) (u : J → U) :=
  (∀ k, LocalEven (region net s 3 (e.symm k).1) (u k)) ∧
    ∀ k l, Commute (u k) (u l)

def Unchanged (e : Square N × α ≃ J) (j : Square N) (r : ℕ) (u v : J → U) :=
  ∀ k, (e.symm k).1 ∉ near N r j → u k = v k

omit [NeZero N] [Fintype α] in
theorem Unchanged.mono {u v : J → U} (h : Unchanged e j r u v) (p : r ≤ t) :
    Unchanged e j t u v := fun k a ↦ h k (fun w ↦ a (near_mono _ p w))

theorem BoundedLayer.inside_list {u : J → U} (h : BoundedLayer net s e u) (j : Square N) (r : ℕ) :
    LocalEven (region net s (r+6) j) ((entries e j (r+3)).map u).prod := by
  apply Parallel.in_list
  intro k hk
  exact (h.1 k).mono (Finset.sup_mono (inside s (entry_iff.mp hk)))

end Onsiteability.Face.Reset
