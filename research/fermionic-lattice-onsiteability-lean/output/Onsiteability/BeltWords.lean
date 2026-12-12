import Onsiteability.BeltAssembly

/-! # Three physical words and the exact multiplication defect on the enlarged belt -/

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

def WordPlacement (p : PhysicalPanel P K net a f) (D₀ : Disk) (d₀ : Cut) (A₀ : Arc)
    (b₀ : ℝ) (l ζ β m : ℕ) : Prop :=
  ∀ (z : Edge (Square N)) (r : Site), r ∈ [ex,ey] →
    round l (coord z.2) ≠ round l (coord z.2+r) →
    p.supp z ⊆ rimSet D₀ ζ β ∧
    (backHalf (coord z.2) = true → p.supp z ⊆ d₀.sector D₀ m (A₀.outside D₀)) ∧
    (bottom (coord z.2) = true → p.supp z ⊆ d₀.sector D₀ m (A₀.first b₀)) ∧
    (top (coord z.2) = true → p.supp z ⊆ d₀.sector D₀ m (A₀.last b₀))

omit [NeZero d] in
theorem WordPlacement.realize
    (pl : WordPlacement p D₀ d₀ A₀ b₀ l ζ β m)
    (wire : Wired p) (rad : GradeRange a u t c₀)
    (fit : FitsDisk D₀ (2*n*(d*N)) ρ) (depth : wordCost n a d ≤ ρ)
    {J : Arc} (take : ∀ z, (p.supp z ⊆ rimSet D₀ ζ β ∧
      (backHalf (coord z.2) = true → p.supp z ⊆ d₀.sector D₀ m (A₀.outside D₀)) ∧
      (bottom (coord z.2) = true → p.supp z ⊆ d₀.sector D₀ m (A₀.first b₀)) ∧
      (top (coord z.2) = true → p.supp z ⊆ d₀.sector D₀ m (A₀.last b₀))) →
        M (coord z.2) = true → p.supp z ⊆ d₀.sector D₀ m J) (g k : B) :
    Implemented net (rimSet D₀ ζ β) (2*n*(d*N)) (wordCost n a d) (rimWord p v l M c₀ g k) ∧
    Implemented net (d₀.sector D₀ m J) 0 (wordCost n a d) (rimWord p v l M c₀ g k) := by
  have a₀ : p.Fits (rimSet D₀ ζ β ∩ d₀.sector D₀ m J) (currentEdges v l M c₀ g k) := by
    intro z m x
    by_contra e
    obtain ⟨w,r,t,v⟩ := rim_active e
    have q := pl z r t v
    exact m (Finset.subset_inter q.1 (take z q w))
  have a₁ := p.implement (wire.arc_read rad g k) a₀
  exact ⟨a₁.on_set Finset.inter_subset_left,
    (a₁.unroll (Finset.inter_subset_left.trans (rim_subset ..)) fit depth).on_set
      Finset.inter_subset_right⟩

omit [NeZero d] in
theorem wired_sectors (wire : Wired p) (rad : GradeRange a u t c₀)
    (step : Degree.BlockLift d e₀ u t c₀)
    (ch : BlockChart K net (2*n*(d*N)) (2*n*d) y)
    (big : 2*(l+1+1) < N)
    (fit : FitsDisk D₀ (2*n*(d*N)) ρ)
    (space : BeltRoom d₀ D₀ A₀ b₀ ρ j (wordCost n a d) (2*n*d) ζ β m i)
    (pl : WordPlacement p D₀ d₀ A₀ b₀ l ζ β m)
    (col : 2*(2*n*d)+1 ∣ 2*n*(d*N))
    (per : 2*rimRange j (wordCost n a d)+1 ∣ 2*n*(d*N))
    (stat : ∀ g, Mobile net (torus (2*n*(d*N))) (2*n*(d*N)) 0 (Z g))
    (mov : ∀ g x, conjugate (Z g) (P.P (g⁻¹ • x)) = P.P x)
    (norm : ∀ g i, Normalizes (Z g) (K i))
    (law : ∀ g k, residueDefect Z U₁ g k = 1)
    (agree : ∀ g, AgreesOn (U₀ g) (U₁ g) ((D₀.core q).sup net))
    (impl : ∀ g, Implemented net (D₀.core ζ) (2*n*(d*N)) j (U₀ g))
    (e : β = defectReach q (j*j))
    (pr : ∀ g, Profile P K (U₀ g) (zoneBits v l u t g)) (c : Cell) :
    ∃ F H Q, d₀.Sectors D₀ A₀ b₀ net i (rimCost j (wordCost n a d) (2*n*d)) F H Q ∧
      (∀ g k, residueDefect Z U₀ g k = Q g k * (F g k * H g k)) ∧
      ∀ g k, Profile P K (F g k * H g k) (arcBits v l east c₀ g k) := by
  obtain ⟨array⟩ := wire.2
  have part (g k : B) : ∃ (Q F H : U),
      Implemented net (d₀.sector D₀ i (A₀.outside D₀)) 0 (rimCost j (wordCost n a d) (2*n*d)) Q ∧
      Implemented net (d₀.sector D₀ i (A₀.first b₀)) 0 (rimCost j (wordCost n a d) (2*n*d)) F ∧
      Implemented net (d₀.sector D₀ i (A₀.last b₀)) 0 (rimCost j (wordCost n a d) (2*n*d)) H ∧
      residueDefect Z U₀ g k = Q * (F * H) ∧
      Profile P K (F * H) (arcBits v l bottom c₀ g k + arcBits v l top c₀ g k) := by
    have w₀ := pl.realize (v := v) (M := backHalf) (J := A₀.outside D₀) wire rad fit space.edge
      (fun _ h ↦ h.2.1) g k
    have w₁ := pl.realize (v := v) (M := bottom) (J := A₀.first b₀) wire rad fit space.edge
      (fun _ h ↦ h.2.2.1) g k
    have w₂ := pl.realize (v := v) (M := top) (J := A₀.last b₀) wire rad fit space.edge
      (fun _ h ↦ h.2.2.2) g k
    have z := rim_remainder p big step mov (fun i ↦ (stat i).localEven.2) norm pr g k
    have b := belt_implementation space fit v col per array ch stat law agree impl e w₀.1 w₁.1 w₂.1 z
    exact b.join_sectors c array.geo.separated space.large space.expand space.split space.lo
      space.hi space.end_le w₀.2 w₁.2 w₂.2 (edge_profile (v := v) (c₀ := c₀) p big backHalf g k)
      (edge_profile (v := v) (c₀ := c₀) p big bottom g k) (edge_profile (v := v) (c₀ := c₀) p big top g k)
  choose Q F H y using part
  refine ⟨F,H,Q,fun g k ↦ ⟨(y g k).2.1,(y g k).2.2.1,(y g k).1⟩,
    fun g k ↦ (y g k).2.2.2.1,fun g k ↦ ?_⟩
  rw [← east_bits]
  exact (y g k).2.2.2.2

end Onsiteability.Face
