import Onsiteability.FaceAgreement
import Onsiteability.RegularNet

/-! # One face operator independent of the temporary ambient torus -/

noncomputable section
namespace Onsiteability

theorem Cut.AgreesOn.aggregate {t : Site → Region} {A : Finset Site} {u v : U}
    (h : ∀ i ∈ A, AgreesOn u v (t i)) : AgreesOn u v (A.sup t) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact agree_all (n := t) (l := []) (by simp)
  | @insert i A _ ih =>
    rw [Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self ..)).sup (ih fun j hj ↦ h _ (Finset.mem_insert_of_mem hj))

namespace Face
open Tangent
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {n D k L : ℕ} {V : G →* U} {v : Site → G →* U} {S : B → U}

def stabilized (f : Family G) (L : ℕ) (v : Site → G →* U) (g : G) :=
  f.op L g * onsiteProduct (torus L).toList v g

theorem promote (h : ∀ i, Onsite e (Carrier.net D i) (v i))
    (p : ∀ g, V g = onsiteProduct (square n).toList v g) (sub : square n ⊆ torus L)
    (g : G) : Cut.AgreesOn (f.op L g * V g) (stabilized f L v g)
      ((inset n k).sup (f.cell.net ⊔ Carrier.net D)) := by
  let t := Carrier.net D
  have gt := Carrier.geometric D
  let I := inset n k
  have agree (J : Finset Site) (a : I ⊆ J) :
      Cut.AgreesOn (onsiteProduct J.toList v g) (onsiteProduct I.toList v g)
        (I.sup (f.cell.net ⊔ t)) := by
    rw [Finset.sup_sup]
    apply Cut.AgreesOn.sup
    · have fix (K : Finset Site) : ∀ X ∈ localAlg (I.sup f.cell.net),
          conjugate (onsiteProduct K.toList v g) X = X := by
        obtain ⟨W,r,z,_⟩ := onsite_product_disk (A := K) gt (fun i _ ↦ h i) 0
        rw [← z]
        exact fun _ hx ↦ (r.1 g).fixes (Prod.disjoint_iff.mp (Carrier.sep D f.cell I K).symm) hx
      exact fun X hx ↦ (fix _ X hx).trans (fix _ X hx).symm
    · refine Cut.AgreesOn.aggregate fun i hi X hx ↦ ?_
      rw [onsiteProduct_exact gt.separated (fun j _ ↦ h j) (Finset.nodup_toList J)
        (Finset.mem_toList.mpr (a hi)) g hx,
        onsiteProduct_exact gt.separated (fun j _ ↦ h j) (Finset.nodup_toList I)
        (Finset.mem_toList.mpr hi) g hx]
  intro X hx
  rw [stabilized,p,conjugate_mul,conjugate_mul,agree _ (inset_sub n k) X hx,
    agree _ ((inset_sub n k).trans sub) X hx]

theorem stable [Finite B] (h : Admissible e f) (s : Section e) (n D : ℕ)
    (V : G →* U) (S : B → U) :
    ∃ N, ∀ L M, Compatible f.cell.q N L → Compatible f.cell.q N M →
      onSquare s f L n D V S = onSquare s f M n D V S := by
  obtain ⟨k,b⟩ := within_box (square n)
  obtain ⟨N,a⟩ := h.truncated_stable s k
  refine ⟨N,fun L M hl hm ↦ ?_⟩
  have eq := (a L M hl hm _ b).1
  funext g
  simp only [onSquare,full,corrected,padLift,eq]

end Face
end Onsiteability
