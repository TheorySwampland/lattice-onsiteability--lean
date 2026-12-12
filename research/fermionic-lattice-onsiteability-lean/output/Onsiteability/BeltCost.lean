import Onsiteability.SectorJoin

/-! # Propagation and radial room for the neutral part of the annular defect -/

noncomputable section
namespace Onsiteability.Face
open Cut
open scoped Classical
variable {L r j k m q a b : ℕ} {D : Disk} {S A : Finset Site}
  {n : Site → Region} {u v w : U} {C H : Circuit}
variable {B : Type} [Group B] {Z U₀ U₁ : B → U}
variable {ζ β : ℕ} {d : Cut}

def rimSet (D : Disk) (ζ β : ℕ) := D.core ζ \ D.core β

def rimRange (j k : ℕ) := (j*j+j*j+j*j) + (k*k+(k*k+k*k))
def rimDepth (j k p : ℕ) := neutralCost (rimRange j k) p
def rimRoom (j k p : ℕ) := rimRange j k + 2*p

theorem rim_subset (D : Disk) (ζ β : ℕ) : rimSet D ζ β ⊆ D.sites 0 :=
  Finset.sdiff_subset.trans (D.core_sub _)

theorem rim_enlarge (fit : FitsDisk D L r) (t : d.inside = D.sites 0)
    (size : k ≤ r) (a : 2*k ≤ ζ) (b : β+2*k ≤ m)
    (x : Site) (hx : x ∈ rimSet D ζ β) : window L k x ⊆ d.belt D m := by
  obtain ⟨l,p⟩ := Finset.mem_sdiff.mp hx
  intro y hy
  have u := fit.near_core size (show 0+2*k ≤ ζ by omega) l hy
  have e : D.core 0 = D.sites 0 := by simp [Disk.core]
  rw [e] at u
  refine Finset.mem_inter.mpr ⟨t.symm ▸ u,Finset.mem_sdiff.mpr
    ⟨D.mono (by simp) u,fun h ↦ p ?_⟩⟩
  exact fit.expand_core size b h (fit.subset (D.core_sub _ l)) (near_of_window hy).rev

theorem rim_spread (s : Separated n) (sub : S ⊆ torus L)
    (z : ∀ i, Mobile n (torus L) L 0 (Z i))
    (u₀ : ∀ i, Mobile n (torus L) L (j*j) (U₀ i))
    (q : Implemented n S L k u) (p : Implemented n S L k v) (h : Implemented n S L k w)
    (g i : B) :
    Mobile n (torus L) L (rimRange j k) (residueDefect Z U₀ g i * (u*(v*w))⁻¹) :=
  (relative_spread z u₀ g i).mul
    ((q.mobile sub s).mul ((p.mobile sub s).mul (h.mobile sub s))).inv

theorem rim_local (fit : FitsDisk D L r) (t : j*j ≤ r)
    (z : ∀ i, Mobile n (torus L) L 0 (Z i))
    (u₀ : ∀ i, Mobile n (torus L) L (j*j) (U₀ i))
    (law : ∀ i l, residueDefect Z U₁ i l = 1)
    (agree : ∀ i, AgreesOn (U₀ i) (U₁ i) ((D.core q).sup n))
    (impl : ∀ i, Implemented n (D.core ζ) L j (U₀ i))
    (e : β = defectReach q (j*j))
    (i : Implemented n (rimSet D ζ β) L k u) (p : Implemented n (rimSet D ζ β) L k v)
    (h : Implemented n (rimSet D ζ β) L k w) (g l : B) :
    LocalEven ((rimSet D ζ β).sup n) (residueDefect Z U₀ g l * (u*(v*w))⁻¹) := by
  subst β
  exact (relative_belt z u₀ law agree fit t (fun i ↦ (impl i).localEven)
    ((D.core_sub _).trans fit.subset) g l).mul (i.localEven.mul (p.localEven.mul h.localEven)).inv

end Onsiteability.Face
