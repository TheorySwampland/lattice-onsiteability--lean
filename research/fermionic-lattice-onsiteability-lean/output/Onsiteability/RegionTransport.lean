import Onsiteability.FaceTiling

/-! # Carry both directions of the local algebra and its specified parity -/

noncomputable section
namespace Onsiteability
open scoped Classical

def Reindexes (u : U) (R S : Region) : Prop :=
  IsEven u.val ∧ Carries u R S ∧ Carries u⁻¹ S R ∧ act u (regionParity R) = regionParity S

variable {w u v : U} {R S T H : Region}

theorem Relabel.Moves.reindexes {d : Device} {x y : Site} {i : ℕ}
    (h : Relabel.Moves w d i x y) (e : IsEven w.val) :
    Reindexes w (d.region x i) (d.region y i) := ⟨e,h.carries,h.inv.carries,h.parity⟩

theorem conjugate_act (w u : U) (X : Op) :
    conjugate (act w u) X = conjugate w (conjugate u (conjugate w⁻¹ X)) := by
  rw [act,conjugate_mul,conjugate_mul]

namespace Reindexes

theorem sup (h : Reindexes w R S) (k : Reindexes w T H)
    (a : Disjoint R T) (b : Disjoint S H) : Reindexes w (R ⊔ T) (S ⊔ H) := by
  refine ⟨h.1,h.2.1.sup k.2.1,h.2.2.1.sup k.2.2.1,?_⟩
  rw [regionParity_sup a,regionParity_sup b,act_mul,h.2.2.2,k.2.2.2]

theorem aggregate {A : Finset Site} {t m : Site → Region} {f : Site → Site}
    (h : ∀ i ∈ A, Reindexes w (t i) (m (f i))) (e : IsEven w.val)
    (a : Separated t) (b : Separated m) (inj : Set.InjOn f A) :
    Reindexes w (A.sup t) ((A.image f).sup m) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.image_empty,Finset.sup_empty]
    exact ⟨e,Carries.bottom _,Carries.bottom _,by rw [parity_bosonic rfl,act_one]⟩
  | @insert i A hi ih =>
    have y : A ⊆ insert i A := Finset.subset_insert _ _
    have d : Disjoint (t i) (A.sup t) :=
      Finset.disjoint_sup_right.mpr fun j hj ↦ a i j fun p ↦ hi (p.symm ▸ hj)
    have k : Disjoint (m (f i)) ((A.image f).sup m) := by
      refine Finset.disjoint_sup_right.mpr fun j hj ↦ ?_
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      exact b _ _ (fun p ↦ hi ((inj (Finset.mem_insert_self ..) (y hx) p).symm ▸ hx))
    rw [Finset.image_insert,Finset.sup_insert,Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self ..)).sup
      (ih (fun j hj ↦ h j (y hj)) (inj.mono (Finset.coe_subset.mpr y))) d k

theorem maps (h : Reindexes w R S) (l : LocalEven R u) : LocalEven S (act w u) :=
  h.2.1.act_even h.1 l

theorem agrees (h : Reindexes w R S) (a : Cut.AgreesOn u v R) :
    Cut.AgreesOn (act w u) (act w v) S := by
  intro X hx
  rw [conjugate_act,conjugate_act,a _ (h.2.2.1 _ hx)]

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {V : G →* U}

theorem onsite (h : Reindexes w R S) (a : Onsite e R V) :
    Onsite e S ((MulAut.conj w).toMonoidHom.comp V) := by
  refine ⟨fun g ↦ h.maps (a.1 g),?_⟩
  change act w (V (parity e)) = _
  rw [a.2,h.2.2.2]

theorem reference (h : Reindexes w R S) (a : Reference e R V) :
    Reference e S ((MulAut.conj w).toMonoidHom.comp V) := by
  obtain ⟨P,m,n,b,i,t,l,_,f⟩ := a
  have fix (g : G) : (act w (V g)).val * conjugate w P = conjugate w P := by
    rw [act_val,← map_mul,f]
  refine ⟨conjugate w P,h.2.1 _ m,(map_ne_zero_iff _ (conjugate w).injective).mpr n,
    by rw [← map_star,b],by rw [← map_mul,i],?_,?_,fix _,fix⟩
  · intro X hx
    obtain ⟨c,hc⟩ := t _ (h.2.2.1 _ hx)
    have g := congrArg (conjugate w) hc
    rw [map_mul,map_mul,← conjugate_mul,mul_inv_cancel,conjugate_one,map_smul] at g
    exact ⟨c,g⟩
  · rw [← h.2.2.2,act_val,← map_mul,l]

end Reindexes
end Onsiteability
