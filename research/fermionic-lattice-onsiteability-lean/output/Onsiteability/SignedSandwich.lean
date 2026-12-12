import Onsiteability.RowMatch

/-! # Locality through the signed edge product on two different tori -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Texture Density.Texture SignWord

variable {M N s r t a : ℕ} [NeZero M] [NeZero N] {i : Square M} {j : Square N}
  {w A B : U} {net : Site → Region}
  {u : Edge (Square M) → U} {v : Edge (Square N) → U}
  {f f' : Edges (Square M)} {g g' : Edges (Square N)}

def EdgeSupport (net : Site → Region) (s : ℕ) (v : Edge (Square N) → U) :=
  ∀ k, LocalEven (region net s 3 k.2) (v k)

def EdgeSame (j : Square N) (r : ℕ) (g g' : Edges (Square N)) :=
  ∀ k, k.2 ∉ near N r j → g k = g' k

theorem EdgeSupport.local_scan (h : EdgeSupport net s v) (j : Square N) (r : ℕ) (g : Edges (Square N)) :
    LocalEven (region net s (r+6) j)
      (scan (form (X N) (Y N)) v (entries (edgeIndex N) j (r+3)) g) := by
  refine scan_local (fun x hx ↦ (h x).mono ?_) _
  exact Finset.sup_mono (inside s (entry_iff.mp hx))

theorem EdgeSupport.trim (h : EdgeSupport net s v) (c : Geometric net)
    (p : 0 < s) (q : Relations (form (X N) (Y N)) v) (b : EdgeSame j (r+3) g g')
    (l : LocalEven (region net s r j) B) :
    let K := form (X N) (Y N)
    let L := entries (edgeIndex N) j (r+3)
    product K v g * B * (product K v g')⁻¹ = scan K v L g * B * (scan K v L g')⁻¹ ∧
    LocalEven (region net s (r+6) j) (product K v g * B * (product K v g')⁻¹) := by
  have e := q.trim (v := B) (entries (edgeIndex N) j (r+3)) g g' (fun x hx ↦ by
    have z : x.2 ∉ near N (r+3) j := fun t ↦ hx (entry_iff.mpr t)
    exact ⟨b x z,fun _ ↦ (h x).commute l (Prod.disjoint_iff.mp (away c p z).symm)⟩)
  refine ⟨e,?_⟩
  rw [e]
  exact ((h.local_scan j r g).mul (l.mono (Finset.sup_mono (mono _ _ (by omega))))).mul
    (h.local_scan j r g').inv

theorem PairAt.signed (h : PairAt net s r i j w A B) (c : Geometric net) (ps : 0 < s)
    (p : 2*(r+4) < M) (q : 2*(r+4) < N)
    (hu : EdgeSupport net s u) (hv : EdgeSupport net s v)
    (m : Relations (form (X M) (Y M)) u) (n : Relations (form (X N) (Y N)) v)
    (x : EdgeSame i (r+3) f f') (y : EdgeSame j (r+3) g g')
    (t : Translated (edgeIndex M) (edgeIndex N) i j (r+3) w u v)
    (l : SameEdges i j (r+4) f g) (k : SameEdges i j (r+4) f' g') :
    let K := form (X M) (Y M)
    let H := form (X N) (Y N)
    PairAt net s (r+6) i j w (product K u f * A * (product K u f')⁻¹)
      (product H v g * B * (product H v g')⁻¹) := by
  obtain ⟨a,b⟩ := hu.trim c ps m x h.1
  obtain ⟨d,e⟩ := hv.trim c ps n y h.2.1
  have r' := fun z (_ : z ∈ offsets (r+3) Bool) ↦ edge_link p q t z
  refine ⟨b,e,?_⟩
  rw [a,d,act_mul,act_mul,Pentagon.act_inv,entries,entries,scan_eq r' l,scan_eq r' k,h.2.2]

end Onsiteability.Face.Reset
