import Onsiteability.CommonDiskPhase

/-!
# Read a second representative against a vanishing witness

If one interval is already valid, every even representative on the
same disk measures a phase in the indicated binary correction class.
The witness for the first interval precedes the second measurement.
-/

noncomputable section
namespace Onsiteability

theorem d3_product {B C : Type} [Group B] [CommGroup C] (u v : B → B → B → C) (g h k l : B) :
    d3 (fun x y z ↦ u x y z * v x y z) g h k l = d3 u g h k l * d3 v g h k l := by
  unfold d3
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv]
  abel

namespace IntervalChoice
open OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r R : ℕ} {a b : Restriction B}
  {i j : IntervalChoice B}

theorem Valid.transfer (hi : i.Valid a D r I F.cell)
    (he : Central e) (hd : D.Large R) (hR : regularBound B r ≤ R) (hI : D.Long R I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hb' : b.BoundaryValid D r F s) (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (hj : j.Factors b D r I F.cell) (hg' : j.EvenAssociators b D r I F.cell) :
    ∃ χ : B → B → Bit, Closed χ ∧
      (∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
        (j.interval b D r I g h * (i.interval a D r I g h)⁻¹) (χ g h)) ∧
      ∃ z : B → B → B → Phase, ∀ g h k l,
        j.four b D r I g h k l * phase (correction s χ g h k l) = phase (d3 z g h k l) := by
  obtain ⟨χ,⟨c,m,z,v⟩,_⟩ :=
    common_disk_phase he hd hR hI ha hb hb' ec ed hi.1 hj hi.2.1 hg'
  refine ⟨χ,c,m,fun x y t ↦ z x y t * i.cochain x y t,fun g h k l ↦ ?_⟩
  rw [v,hi.2.2.2 g h k l,d3_product,map_mul,mul_assoc,mul_assoc,
    ← map_mul,correction_two,map_one,mul_one]

end IntervalChoice
end Onsiteability
