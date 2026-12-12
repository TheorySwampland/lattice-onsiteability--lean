import Onsiteability.FirstControls

/-! # The physical residual on every output column, with the recorded block chart -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette SignWord
open scoped Classical
variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {f : Family G} {M N D j r k m n b a d : ℕ}
  {pn : 0 < n} {v R : Site → G →* U} {X : G → U}
  {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
  {V : VertexRule B} {α : VertexPhase B}
  {u t : B → Bits B} {c : B → B → Bits B}
namespace Setup
variable (L : Setup S q b C N) (p : Letters e (2*n*N) I)
  {P : Resolution ((torus (2*n*N)).sup (register B)) (torus (2*n*N) → B)}

theorem relative_read (size : vertexSize b r j m ≤ n)
    (pat : IsPattern p.single P) (pos : 0 < 2*n*N) {W : Circuit}
    (w : ∀ x, OnColumn (P.P x) (value W) (L.firstPair (onGrid N (torusField pos (2*n) x))))
    (g : B) (x : torus (2*n*N) → B) :
    OnColumn (P.P x) (L.relative p W g) (L.residue g (onGrid N (torusField pos (2*n) x))) := by
  have e := Letters.target (p := p) (T := L.T) pat L.pad.ref.1 s g x
  have l := relative_column (register_sep f.cell D B _ _) (P.mem x)
    (L.pad.input.1 (lift s g)) (L.pad.ref.1 _) (p.genuine.1 _)
    (L.firstPair_local size _) (L.firstPair_local size _) (w x) (w (g⁻¹ • x)) e
  rw [residue,reduced,output,Onsiteability.residue,proj_lift,smul_inv_smul]
  exact l

end Setup


variable [NeZero N] [NeZero d]

omit [Group B] [Fintype B] in
theorem zone_chart (f₀ : Cell) (D : ℕ) (B : Type) (pn : 0 < n)
    (size : vertexSize b r j m ≤ n) :
    BlockChart (zones f₀ D n b r j m d B (N := N)) (recorded f₀ D B) (2*n*(d*N)) (2*n*d)
      (fun i ↦ shift (2*n*d) (Texture.rep i)) := by
  refine ⟨zone_disjoint pn (NeZero.pos d),?_,fun i ↦ ?_⟩
  · have hd := NeZero.pos d
    rw [← Nat.mul_assoc (2*n) d N]
    exact Texture.anchor_injective (by positivity)
  exact (zones_window size d i).trans (Finset.sup_mono_fun (fun _ _ ↦ le_sup_left))

omit [Group B] [Fintype B] in
theorem zone_register (c : Cell) (D b r j m : ℕ) (B : Type) (pn : 0 < n) :
    Disjoint (Finset.univ.sup (zones c D n b r j m d B (N := N)))
      ((torus (2*n*(d*N))).sup (register B)) :=
  (register_sep c D B _ _).mono_left (zone_sub pn c D b r j m B d N)

end Onsiteability.Face
