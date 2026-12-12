import Onsiteability.PieceLaw

/-!
# Equation (12) for the actual second control

The vertex factor used in the product and in the twisted multiplication
is the same function of the local matrix action in each occurrence.
-/

noncomputable section
namespace Onsiteability.Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}
variable {c : Cell}

def VertexLaw (s : Section e) (K : Grid N → Region) (T' : G →* U)
    (X : B → (Grid N → B) → U) : Prop :=
  let V := fun i g z ↦ Piece.unitary (K i) (X g z)
  let ε := fun i g z ↦ Piece.degreeAt (K i) (X g z)
  (∀ g z, Piece.Factors K Finset.univ (X g z)) ∧
  (∀ g h z, X (g*h) z = X g z * act (T' (lift s g)) (X h (g⁻¹ • z))) ∧
  ∀ i g h z, ε i (g*h) z = ε i g z * ε i h (g⁻¹ • z) ∧
    ∃! a : Phase, V i (g*h) z =
      phase a * (V i g z * act (T' (lift s g)) (V i h (g⁻¹ • z)))

theorem VertexEquations.law (eq : VertexEquations s c D n b r j m A T A' T' Y P E)
    (pad : CommonPad e c D (2*n*N) m q A T Q A' T') (pn : 0 < n) (p : 0 < N) :
    VertexLaw s (atVertex (balanced c D B) n (edgeLoss b (radius r j m))) T'
      (reduced s A' T' Y P E) := by
  have h := eq.factors pn p
  obtain ⟨_,_,_,_,mul,_,l⟩ := eq
  refine ⟨h,mul,fun i g k z ↦ ?_⟩
  have a := pad.stationary (lift s g)
  let t := balanced c D B
  let r' := edgeLoss b (radius r j m)
  have f (i : Grid N) : Carries (T' (lift s g)) (atVertex t n r' i) (atVertex t n r' i) :=
    Carries.aggregate fun x hx ↦ a.zero_at (Finset.Subset.refl _) (corner_sub pn p r' i hx)
  have e := (l (g*k) z).1
  rw [← vertex_whole] at e
  exact (h (g*k) z).twist (h g z) (h k (g⁻¹ • z))
    (vertex_disjoint (balanced_geo _ _ _).separated pn p r') e
    (Cut.preserves_even a.localEven.2) (fun j _ ↦ f j) (mul g k z) (Finset.mem_univ i)

variable {K : Grid N → Region} {X : B → (Grid N → B) → U}

theorem VertexLaw.total (law : VertexLaw s K T' X) (g : B) (z : Grid N → B) :
    (∏ i, Piece.degreeAt (K i) (X g z)) = 1 ∧
    ∃! a : Phase, X g z = phase a * across (fun i ↦ Piece.unitary (K i) (X g z)) :=
  (law.1 g z).2

theorem VertexLaw.closed (law : VertexLaw s K T' X) (i : Grid N) (g h : B) (z : Grid N → B) :
    Piece.degreeAt (K i) (X (g*h) z) =
      Piece.degreeAt (K i) (X g z) * Piece.degreeAt (K i) (X h (g⁻¹ • z)) :=
  (law.2.2 i g h z).1

theorem VertexLaw.projective (law : VertexLaw s K T' X) (i : Grid N) (g h : B) (z : Grid N → B) :
    ∃! a : Phase, Piece.unitary (K i) (X (g*h) z) =
      phase a * (Piece.unitary (K i) (X g z) * act (T' (lift s g)) (Piece.unitary (K i) (X h (g⁻¹ • z)))) :=
  (law.2.2 i g h z).2

end Onsiteability.Face
