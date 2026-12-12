import Onsiteability.WindowSample

/-! # A sector uses only translated anchors present on the rim -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {R T : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {V : G →* U} {A : B → U} {u : U} {f : Config L → Angle}
variable {d : ℕ} {M : Finset Point} {v : B → Density.Rule L Angle}
  {a b : B → B → Density.Rule L Angle} {c : B → B → B → Density.Rule L Angle}
variable {net : Site → Region} {S : Finset Site} {m k q r : ℕ}
open Interaction

theorem implement_add {f g : Config L → Angle}
    (h : Implemented net S 0 k (readGate p x f)) (t : Implemented net S 0 m (readGate p x g)) :
    Implemented net S 0 (k+m) (readGate p x (fun y ↦ f y + g y)) := by
  obtain ⟨C,a,b⟩ := h
  obtain ⟨H,e,l⟩ := t
  exact ⟨_,a.chain e,by rw [value_append,b,l,read_add]⟩

theorem implement_sub {f g : Config L → Angle}
    (h : Implemented net S 0 k (readGate p x f)) (t : Implemented net S 0 m (readGate p x g)) :
    Implemented net S 0 (k+m) (readGate p x (fun y ↦ f y - g y)) := by
  obtain ⟨H,e,l⟩ := t
  simp only [sub_eq_add_neg]
  apply implement_add h
  exact ⟨_,e.adj,by rw [adjCircuit_value,l,read_neg]⟩

def crossing (M : Finset Point) (i z : Point) : Prop :=
  (z-i ∈ M ∧ z ∉ M) ∨ (z ∈ M ∧ z-i ∉ M)

def EdgeFits (p : Resolution R I) (x : I → Config L) (net : Site → Region)
    (S : Finset Site) (M : Finset Point) (J : Mask) (q d r k : ℕ) (i : Point) :=
  ∀ z, crossing M i z → J z = true →
    ReadsAround p x net q r k (shift d z) ∧ FitsAnchor S q r k (shift d z)

def pairCost (q r k : ℕ) := coloringBound (r+q*k) + coloringBound (r+q*k)

theorem rim_circuit {u : Density.Rule L Angle} (dep : Depends k u)
    (g : B) (hq : 0 < q) (hd : 0 < d) {J : Mask} {i : Point}
    (h : EdgeFits p x net S M J q d r k i) :
    Implemented net S 0 (pairCost q r k)
      (readGate p x (fun y ↦ rim M J i (sample d (g • y) u))) := by
  have plus (z) (hz : z ∈ (plus M i).filter (fun j ↦ J j)) :=
    h z (Or.inl (plus_iff.mp (Finset.mem_filter.mp hz).1)) (Finset.mem_filter.mp hz).2
  have minus (z) (hz : z ∈ (minus M i).filter (fun j ↦ J j)) :=
    h z (Or.inr (minus_iff.mp (Finset.mem_filter.mp hz).1)) (Finset.mem_filter.mp hz).2
  exact implement_sub
    (face_circuit dep g hq hd (fun z h ↦ (plus z h).1) (fun z h ↦ (plus z h).2))
    (face_circuit dep g hq hd (fun z h ↦ (minus z h).1) (fun z h ↦ (minus z h).2))

end Onsiteability.Plaquette
