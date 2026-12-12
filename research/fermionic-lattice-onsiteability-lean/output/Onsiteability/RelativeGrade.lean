import Onsiteability.RelativeRead

/-! # The graded incidence of the actual controlled vertex residual -/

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
variable [NeZero N] [NeZero d]
  {L : Setup S q b C (d*N)}
  {p : Letters e (2*n*(d*N)) I}
  {P : Resolution ((torus (2*n*(d*N))).sup (register B)) (torus (2*n*(d*N)) → B)}

def fullBits (n d N : ℕ) [NeZero N] (pos : 0 < 2*n*(d*N))
    (u t : B → Bits B) (g : B) (x : torus (2*n*(d*N)) → B) :=
  Texture.incidence (Texture.X N) (Texture.Y N)
    (edgeValues d (g⁻¹ • torusField pos (2*n) x) (u g) (t g))

theorem Setup.Uses.relative_profile (y : L.Uses V α) (size : vertexSize b r j m ≤ n)
    (lifted : Degree.BlockLift d (inputBits V) u t c)
    (pat : IsPattern p.single P) (pos : 0 < 2*n*(d*N)) {W : Circuit}
    (w : ∀ x, OnColumn (P.P x) (value W)
      (L.firstPair (onGrid (d*N) (torusField pos (2*n) x)))) (g : B) :
    Profile P (zones f.cell D n b r j m d B (N := N)) (L.relative p W g)
      (fullBits n d N pos u t g) := by
  refine ⟨fun x ↦ L.residue g (onGrid (d*N) (torusField pos (2*n) x)),
    zone_register _ _ _ _ _ _ _ pn,fun x ↦ ?_,L.relative_read p size pat pos w g⟩
  obtain ⟨i,a,_⟩ := Letters.exact_field pat pos x
  have h := smul_periodic (p.field_periodic i) g⁻¹
  rw [a] at h
  have z := y.edge_action lifted h g
  rw [grid_smul,smul_inv_smul] at z
  exact z

theorem Setup.target_zones (L : Setup S q b C (d*N)) (p : Letters e (2*n*(d*N)) I)
    (g : G) (i : Texture.Square N) :
    Cut.Normalizes (L.target p g) (zones f.cell D n b r j m d B i) := by
  have d' := (zone_register (d := d) (N := N) f.cell D b r j m B pn).symm.mono_right
    (Finset.le_sup (Finset.mem_univ i))
  exact (L.zone_reference g i).mul (Cut.Normalizes.disjoint (p.genuine.1 g) d')

omit [NeZero N] [NeZero d] in
theorem Setup.target_even (L : Setup S q b C (d*N)) (p : Letters e (2*n*(d*N)) I)
    (g : G) :
    LocalEven ((torus (2*n*(d*N))).sup (recorded f.cell D B)) (L.target p g) :=
  ((L.pad.ref.1 g).mono (Finset.sup_mono_fun (fun _ _ ↦ le_sup_left))).mul
    ((p.genuine.1 g).mono (Finset.sup_mono_fun (fun _ _ ↦ le_sup_right)))

end Onsiteability.Face
