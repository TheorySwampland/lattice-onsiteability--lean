import Onsiteability.VertexCover

/-!
# The residual action preserves each full vertex algebra

The numerical bound depends only on the earlier propagation radii
and the strip width. The face size can be chosen afterwards.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Cut

variable {N n a w : ℕ} {u : U} {t : Site → Region}

def others (n a : ℕ) {N : ℕ} (i : Grid N) := vertices n N a \ corner n a i

theorem corner_others (pn : 0 < n) (p : 0 < N) (w a : ℕ) (i : Grid N) :
    Disjoint (corner n w i) (others n a i) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨l,_,r⟩ := Finset.mem_biUnion.mp h
  by_cases d : i = l
  · subst l
    exact k r
  exact Finset.disjoint_left.mp (corner_apart pn p d) hx r

theorem corner_split (t : Site → Region) (n a : ℕ) (i : Grid N) :
    (corner n a i).sup t ⊔ (others n a i).sup t = (vertices n N a).sup t := by
  rw [← Finset.sup_union,others,Finset.union_sdiff_of_subset (corner_in i)]

theorem corner_carries (pn : 0 < n) (p : 0 < N) (g : Separated t) (hn : a+w ≤ n)
    (m : Mobile t (torus (2*n*N)) (2*n*N) w u) (l : LocalEven ((vertices n N a).sup t) u)
    (i : Grid N) : Carries u ((corner n a i).sup t) ((corner n a i).sup t) := by
  have h : Carries u ((corner n a i).sup t) ((corner n (a+w) i).sup t) := by
    have y := m.inv.inv_patch (corner_sub pn p a i) (C := corner n (a+w) i)
      (fun _ hx _ hy v ↦ corner_cone pn p hn hx hy v)
    rw [inv_inv] at y
    exact y
  have d := Prod.disjoint_iff.mpr (g.on_sets (corner_others pn p a a i))
  have z := Prod.disjoint_iff.mpr (g.on_sets (corner_others pn p (a+w) a i))
  intro X hx
  rw [← local_relative d,mem_relative,corner_split]
  exact ⟨l.ad_mem (localAlg_mono (Finset.sup_mono (corner_in i)) hx),
    fun Y hy ↦ local_pair z Y hy _ (h _ hx)⟩

theorem corner_normalizes (pn : 0 < n) (p : 0 < N) (g : Separated t) (hn : a+w ≤ n)
    (m : Mobile t (torus (2*n*N)) (2*n*N) w u) (l : LocalEven ((vertices n N a).sup t) u)
    (i : Grid N) : Normalizes u ((corner n a i).sup t) :=
  le_antisymm (image_le (corner_carries pn p g hn m l i))
    (le_image (corner_carries pn p g hn m.inv l.inv i))

def vertexSize (b r j m : ℕ) :=
  max (edgeSize r b (radius r j m)) (edgeLoss b (radius r j m) + residualRange b r j m)

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}

variable (eq : GridEquations s f n D j r k m Y v R A T P)
  (pad : CommonPad e f.cell D (2*n*N) m q A T Q A' T')
  (H : OpenGates s f.cell D n b (radius r j m) A T Y P E)
  (pn : 0 < n) (p : 0 < N)
  (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n)
include eq pad H pn p wide size

theorem GridEquations.vertex_support (g : B) (z : Grid N → B) :
    let t := balanced f.cell D B
    let a := edgeLoss b (radius r j m)
    let U := reduced s A' T' Y P E g z
    LocalEven ((vertices n N a).sup t) U ∧
    Mobile t (torus (2*n*N)) (2*n*N) (residualRange b r j m) U ∧
    ∀ i : Grid N, Normalizes U ((corner n a i).sup t) := by
  have h := (max_le_iff.mp size).2
  have ha := (Nat.le_add_right ..).trans h
  have rm := (margin_le_loss ..).trans ha
  obtain ⟨l,u⟩ := eq.reduced_grid pad H pn p rm wide g z
  have e : b ≤ edgeLoss b (radius r j m) := (Nat.le_add_right ..).trans (margin_le_loss ..)
  have b' := strip_to_vertices e ha l (eq.middle_cancel pad H pn p ha g z)
  exact ⟨b',u,corner_normalizes pn p (balanced_geo _ _ _).separated h u b'⟩

end Onsiteability.Face
