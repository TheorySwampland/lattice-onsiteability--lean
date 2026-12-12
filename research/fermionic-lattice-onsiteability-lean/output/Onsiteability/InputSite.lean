import Onsiteability.InteriorTile

/-! # Reduce both auxiliary products on the input to the site of the observable -/

noncomputable section
namespace Onsiteability.Face.Reset
open Tangent Relabel

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable (L : Setup S q b C N) {x : Site} (hq : RegularCopy e q)

def aux (x : Site) (g : G) := L.mesh.aux x g * q x g

include hq in
theorem aux_local (hx : x ∈ torus (2*n*N)) (g : G) :
    LocalEven (balanced f.cell D B x) (aux L x g) :=
  (((L.mesh.data.1 _ hx).1.1 g).mono (le_trans le_sup_right le_sup_left)).mul
    (((hq.1 x).1.1 g).mono le_sup_right)

include hq in
theorem input_site (hx : x ∈ torus (2*n*N)) (g : G) :
    Cut.AgreesOn (L.A g) (f.op (2*n*N) g * aux L x g) (balanced f.cell D B x) := by
  have y := (balanced_geo f.cell D B).separated
  have p (x g) : LocalEven (balanced f.cell D B x) (q x g) := ((hq.1 x).1.1 g).mono le_sup_right
  have t (i) (hi : i ∈ torus (2*n*N)) (g) : LocalEven (balanced f.cell D B i) (L.mesh.aux i g) :=
    ((L.mesh.data.1 _ hi).1.1 g).mono (le_trans le_sup_right le_sup_left)
  intro X hx'
  rw [L.pad.input_eq,L.pad.product,(L.mesh.input g).1,stabilized,aux,mul_assoc,
    conjugate_mul,conjugate_mul,conjugate_mul,conjugate_mul,
    site_product_on y (fun i _ ↦ p i) hx g X hx',site_product_on y t hx g _ ((p x g).ad_mem hx')]

end Onsiteability.Face.Reset
