import Onsiteability.ReferenceScore

/-! # Exact cap scores in the centered chart -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette
open Onsiteability.Texture (Square Edge Edges rep reduce)
open scoped Classical
variable {B : Type} [Group B] [Fintype B]
  {N n d D b r j m a : ℕ} [NeZero N] [NeZero d] {c : Cell}
  {net aux : Site → Region} {K : Square N → Region} {f : Square N → Address}
  {P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B)}
variable {p : PhysicalPanel P K net a f} {u t : B → Bits B} {c₀ : B → B → Bits B}
  {v : 0 < 2*n*(d*N)} {l : ℕ} {M : Mask}
variable {Z : B → U} {U₀ : B → U} {e₀ : B → Bits B}
variable {D₀ : Disk} {q τ ζ ρ k : ℕ} {A S : Finset Site} {V : U} {g : B}
  {y : Square N → Site}
open Cut
variable {A₀ : Arc} {d₀ : Cut} {b₀ : ℝ} {β i : ℕ} {U₁ : B → U}

theorem register_boson (B : Type) (S : Finset Site) : (S.sup (register B)).1 = ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S _ ih =>
    rw [Finset.sup_insert]
    change (∅ : Finset Address) ∪ (S.sup (register B)).1 = _
    rw [ih,Finset.empty_union]

omit [NeZero d] in
theorem column_score {T : Finset (Square N)} {R : Region} {C : B → B → U}
    (bos : ((torus (2*n*(d*N))).sup aux).1 = ∅)
    (dj : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (sub : T.sup K ≤ R) (off : ∀ i, i ∉ T → Disjoint R (K i))
    (lo : lower (-(l:ℤ)) ∈ T.image coord) (hi : upper l ∉ T.image coord)
    (norm : ∀ g, Normalizes (Z g) R) (even : ∀ g, IsEven (Z g).val)
    (mov : ∀ g x, conjugate (Z g) (P.P (g⁻¹ • x)) = P.P x)
    (pr : ∀ g, Profile P K (U₁ g) (zoneBits v l u t g))
    (ar : ∀ g h, Profile P K (C g h) (arcBits v l Plaquette.east c₀ g h)) :
    GradeRead (fun g ↦ U₁ g * Z g) C R d c₀ := by
  refine ⟨round l,-(l:ℤ),l,T.image coord,round_column l,by omega,lo,hi,
    _,_,inferInstance,P,torusField v (2*n),?_,?_⟩
  · intro g x
    obtain ⟨eq,z,h⟩ := (pr g).with_target dj sub off bos (norm g) (even g) _ _ (mov g x)
    exact ⟨g⁻¹ • x,z,rfl,eq,h⟩
  intro g h x
  have inj : Function.Injective (coord (N := N)) :=
    Function.LeftInverse.injective (g := reduce N) reduce_coord
  refine ⟨(ar g h).fixed x,?_⟩
  rw [score,cap,Finset.sum_image inj.injOn]
  exact (ar g h).cap dj sub off (fun j ↦ boson_fixed bos (P.mem j) R) x

end Onsiteability.Face
