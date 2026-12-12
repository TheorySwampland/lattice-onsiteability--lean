import Onsiteability.DiskTensor
import Onsiteability.SpinTwist
import Onsiteability.Reference

/-!
# A genuine graded regular action on a whole finite set of slots

Each site uses a single complex fermion and a quotient label. The size,
the onsite reference condition and the simultaneous rotation formula are
independent of the length of the interval.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

theorem onsiteProduct_exact {n : Site → Region} {l : List Site} {v : Site → G →* U}
    (hs : Separated n) (hv : ∀ i ∈ l, Onsite e (n i) (v i))
    (hn : l.Nodup) {j : Site} (hj : j ∈ l) (g : G) {X : Op} (hx : X ∈ localAlg (n j)) :
    conjugate (onsiteProduct l v g) X = conjugate (v j g) X := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hv' (k) (hk : k ∈ l) := hv k (List.mem_cons_of_mem i hk)
    change conjugate (v i g * onsiteProduct l v g) X = _
    rw [conjugate_mul]
    rcases List.mem_cons.mp hj with h | h
    · subst i
      have ht : LocalEven (l.toFinset.sup n) (onsiteProduct l v g) := by
        apply local_product
        intro u hu
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
        exact ((hv' k hk).1 g).mono (Finset.le_sup (List.mem_toFinset.mpr hk))
      have hd : Disjoint (l.toFinset.sup n) (n j) :=
        Finset.disjoint_sup_left.mpr fun k hk ↦ hs k j
          (fun he ↦ hi (he ▸ List.mem_toFinset.mp hk))
      rw [ht.fixes (Prod.disjoint_iff.mp hd) hx]
    · have hd := hs i j (fun he ↦ hi (he.symm ▸ h))
      rw [ih hv' hn h,((hv i (List.mem_cons_self ..)).1 g).fixes (Prod.disjoint_iff.mp hd)
        (((hv' j h).1 g).ad_mem hx)]

namespace RegularNet

def mode (tag : ℕ) (i : Site) : Address := (i,tag,0)
def label (B : Type) (tag : ℕ) (i : Site) : Address := (i,tag,Nat.card B - 1)
def slot (B : Type) (tag : ℕ) (i : Site) : Region := ({mode tag i},{label B tag i})

theorem geometric (B : Type) (tag : ℕ) : Geometric (slot B tag) := by
  intro i
  simp [slot,Located,mode,label]

theorem asDevice (B : Type) (tag : ℕ) (i : Site) :
    slot B tag i = Device.region ⟨1,Nat.card B - 1⟩ i tag := by
  simp [slot,mode,label,Device.region,Finset.range_one]

variable [Finite B] (s : Section e) (he : Central e)

include s he in
theorem single (tag : ℕ) (i : Site) :
    ∃ v : G →* U, Onsite e (slot B tag i) v ∧ Reference e (slot B tag i) v ∧
      SpinTwist v (mode tag i) (label B tag i) := by
  classical
  let _ := Fintype.ofFinite B
  let R : Region := ({mode tag i},∅)
  have hx : mode tag i ∈ R.1 := by simp [R]
  have hz : label B tag i ∉ R.2 := by simp [R]
  have hn : 0 < Nat.card B := Nat.card_pos
  have hd : Fintype.card B = level (label B tag i) + 1 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card B = Nat.card B - 1 + 1
    omega
  let σ := Fintype.equivFinOfCardEq hd
  have hR : slot B tag i = R ⊔ (∅,{label B tag i}) := by simp [R,slot]
  rw [hR]
  exact ⟨_,regularRep_onsite s he hz σ,regularRep_reference s he hz σ,
    regular_spinTwist s he hx hz σ⟩

include s he in
theorem realize (tag : ℕ) (A : Finset Site) (r : ℕ) :
    ∃ v : Site → G →* U, ∃ V : G →* U,
      (∀ i, Onsite e (slot B tag i) (v i) ∧ Reference e (slot B tag i) (v i)) ∧
      Onsite e (A.sup (slot B tag)) V ∧ (∀ g, V g = onsiteProduct A.toList v g) ∧
      (∀ g, DiskQCA (slot B tag) A r (V g)) ∧
      ∀ i ∈ A, SpinTwist V (mode tag i) (label B tag i) := by
  choose v hv hr ht using single s he tag
  obtain ⟨V,hV,hp,hq⟩ := onsite_product_disk (A := A) (geometric B tag) (fun i _ ↦ hv i) r
  refine ⟨v,V,fun i ↦ ⟨hv i,hr i⟩,hV,hp,hq,fun i hi g ↦ ?_⟩
  have ha : act (V g) (majorana (mode tag i)) = act (v i g) (majorana (mode tag i)) := by
    rw [hp]
    exact Subtype.ext (onsiteProduct_exact (geometric B tag).separated (fun j _ ↦ hv j)
      (Finset.nodup_toList A) (Finset.mem_toList.mpr hi) g (majorana_mem (by simp [slot])))
  rw [majoranaTwist,ha]
  exact ht i g

end RegularNet
end Onsiteability
