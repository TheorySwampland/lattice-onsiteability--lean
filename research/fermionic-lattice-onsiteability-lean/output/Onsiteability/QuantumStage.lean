import Onsiteability.ScalarStage

/-!
# The actual operator equation for the texture correction

Refine the columns only after applying the first four controls. The
previously used edge slot carries the required fresh input sign on the
reference side. No commutation between that slot and the controls is used.
-/

noncomputable section
namespace Onsiteability
open SignWord

theorem OnColumn.angle {P : Op} {u v : U} {z : Phase} {a : Angle}
    (h : OnColumn P u (phase z * v)) (k : Additive.ofMul z = a) (Q : Op) :
    u.val * (P * Q) = scalar a * (v.val * (P * Q)) := by
  subst a
  rw [← mul_assoc (scalar _)]
  exact OnColumn.restrict h _

namespace Face
open Density Density.Texture
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}
variable {I : Type} [Fintype I] [Fintype B] {p : Letters e (2*n*(d*N)) I}
  {W : Circuit} {δ : B → (Grid (d*N) → B) → Phase}
variable {F : B → Density.Rule (Grid d → B) Angle}

def paired (d : ℕ) (F : B → Density.Rule (Grid d → B) Angle) (g : B) :
    Density.Rule (PairAlphabet d B) Angle := Density.letters Prod.fst (F g)

omit [NeZero d] [NeZero N] in
theorem Setup.reference_product (L : Setup S q b C (d*N)) (p : Letters e (2*n*(d*N)) I) :
    ∃ w, Onsite e ((torus (2*n*(d*N))).sup (recorded f.cell D B)) w ∧
      ∀ g, w g = L.T g * p.action g := by
  have w := onsite_pair L.pad.ref p.genuine (register_sep ..)
  rw [← Finset.sup_sup] at w
  exact ⟨_,w,fun _ ↦ rfl⟩

theorem Setup.QuantumAt.stage (h : L.QuantumAt V u t a p W δ)
    (hq : RegularCopy e q) (col : HasColumns s q) (val : DensityAt d N δ F) :
    Texture.Stage s (Prod.snd : PairAlphabet d B → B) (recorded f.cell D B)
      (2*n*(d*N)) (2*n*d) N (2*n*d)
      (fun g ↦ (value W)⁻¹ * (L.A g * p.action g) * value W)
      (fun g ↦ L.T g * p.action g) (paired d F) := by
  obtain ⟨J,i,⟨y⟩⟩ := col.readout hq L.pad.product
  obtain ⟨R,hR,r⟩ := L.reference_product p
  obtain ⟨z,v⟩ := val
  have pd := NeZero.pos d
  have m := fun g ↦ (L.mesh.ref_all g).2.localEven
  let P := dual p y f.cell D pn pd
  refine ⟨R,hR,r,I × J,inferInstance,P,blockMode n d,mode_injective pn pd,
    mode_recorded _ _ _ pd,fun g j l ↦ ?_,fun g ↦ ⟨z (e.rightHom g),fun j ↦ ?_⟩⟩
  · change Rotates ((dualRead p y f.cell D).P j) _ _
      (coeff (omega s) g (y.read j.2 (blockSite n d (Texture.reduce N (Texture.rep l)))))
    rw [Texture.reduce_rep]
    exact y.rotation p L.pad.slot m L.pad.ref_eq g j _ (block_site_mem pn pd l)
  obtain ⟨i,b,k,x⟩ := h.2.2.2.2.2 g j.1
  obtain ⟨l,t,a⟩ := y.move_both p L.pad.slot m L.pad.ref_eq g j i k
  refine ⟨(i,l),dual_shift p y pn pd b t,a,?_⟩
  rw [paired,letters_total]
  exact OnColumn.angle x (v (p.field j.1) (p.field_periodic _) _) (y.joint.P j.2)

end Face
end Onsiteability
