import Onsiteability.CapAnchor

/-! # A cap readout stable under the actual change of basis -/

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
open Plaquette.Round
variable {C : B → B → U} {w : ℕ}

omit [NeZero d] in
theorem physical_score (hp : 0 < 2*n*d) (hl : 0 < l) (sl : 2*n*d ≤ w)
    (big : 2*(l+1+1) < N) (eq : D₀ = disk (2*n*d) l w)
    (ins : d₀.inside = D₀.sites 0) (fit : FitsDisk D₀ (2*n*(d*N)) ρ)
    (large : D₀.Large r) (room : wide w+8*m+8*(2*(2*n*d)) ≤ r) (rad : 2*(2*n*d) ≤ ρ)
    (ch : BlockChart K net (2*n*(d*N)) (2*n*d) (fun i ↦ shift (2*n*d) (rep i)))
    (sp : Separated net) (bos : ((torus (2*n*(d*N))).sup aux).1 = ∅)
    (stat : ∀ g, Mobile net (torus (2*n*(d*N))) (2*n*(d*N)) 0 (Z g))
    (mov : ∀ g x, conjugate (Z g) (P.P (g⁻¹ • x)) = P.P x)
    (norm : ∀ g i, Normalizes (Z g) (K i))
    (pr : ∀ g, Profile P K (U₁ g) (zoneBits v l u t g))
    (ar : ∀ g h, Profile P K (C g h) (arcBits v l Plaquette.east c₀ g h)) :
    ∃ R S, Disjoint R S ∧
      (patch d₀.inside (d₀.capSites D₀ (bufferNat r) (eastArc D₀).start) m).sup net ≤ R ∧
      (patch d₀.inside (d₀.capSites D₀ (bufferNat r)
        ((eastArc D₀).start+(eastArc D₀).length)) m).sup net ≤ S ∧
      GradeRead (fun g ↦ U₁ g * Z g) C R d c₀ := by
  let k := bufferNat r+8*m
  let I := eastArc D₀
  let A := d₀.capSites D₀ k I.start
  let T := touched (2*n*(d*N)) (2*n*d) (fun i : Square N ↦ shift (2*n*d) (rep i)) A
  have b := bufferNat_le r
  have t : k+8*(2*(2*n*d)) ≤ 2*bufferNat r := by unfold k; omega
  have h : 2*((2*bufferNat r:ℕ):ℝ) ≤ D₀.radius := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,bufferNat_cast]
    unfold Disk.Large at large
    linarith [buffer_pos r]
  have a : 2*(k:ℝ) ≤ D₀.radius :=
    le_trans (by exact_mod_cast (show 2*k ≤ 2*(2*bufferNat r) by omega)) h
  have long := east_long large
  obtain ⟨lo,hi⟩ := anchors hp hl sl big (Nat.mul_assoc (2*n) d N).symm eq ins fit
    (large.lower (by omega)) (k := k) (by unfold k; omega) (by omega) rad t h long
  have sub : A ⊆ torus (2*n*(d*N)) :=
    Finset.inter_subset_left.trans (ins.symm ▸ fit.subset)
  refine ⟨A.sup net ⊔ T.sup K,(d₀.capSites D₀ (2*bufferNat r) (I.start+I.length)).sup net,
    ?_,(Finset.sup_mono (Cut.patch_cap le_rfl a)).trans le_sup_left,
    Finset.sup_mono (Cut.patch_cap (by omega) h),?_⟩
  · exact (Prod.disjoint_iff.mpr (sp.on_sets (long.caps.mono_right Finset.inter_subset_right))).mono_left
      (ch.selected fit ins rad v t h)
  exact column_score bos ch.disjoint le_sup_right (fun _ ↦ ch.off sp) lo hi
    (fun g ↦ (stat g).fixed_enlargement sub (norm g) T) (fun g ↦ (stat g).localEven.2) mov pr ar

end Onsiteability.Face
