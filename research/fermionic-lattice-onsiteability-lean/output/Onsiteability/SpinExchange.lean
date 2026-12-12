import Onsiteability.TableUnitary
import Onsiteability.ModeExchange

/-! # Exchange the prescribed matrix units, including their off-diagonal phases -/

noncomputable section
namespace Onsiteability
open scoped Classical
open Cut

namespace Cut.Table
variable {I J : Type} [Fintype I] [Fintype J] {R : Region}
  (p q : Table R I) (r s : Table R J)

theorem tensor_right (h : ∀ i j k l, Commute (p.E i j) (r.E k l))
    (k : ∀ i j a b, Commute (q.E i j) (s.E a b)) {w : U}
    (hw : ∀ i j, conjugate w ((p.tensor r h).E i j) = (q.tensor s k).E i j) (i j : J) :
    conjugate w (r.E i j) = s.E i j := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ ↦ hw (a,i) (a,j)
  simpa only [tensor,← map_sum,← Finset.sum_mul,p.total,q.total,one_mul] using he

def spinTable {x : Address} (hx : x ∈ R.2) : Table R (Fin (level x + 1)) where
  E := spin x
  mem := spin_mem hx
  adj := star_spin x
  mul i j k l := by
    rw [spin,spin,Boson.matrixUnit_mul]
    split_ifs <;> rfl
  total := Boson.matrixUnit_sum level Fock x

end Cut.Table

namespace Relabel

abbrev Slot := ℕ × ℕ
def atom (a : Slot) (x : Site) : Region := ({(x,a)},{(x,a)})
def Spins (w : U) (a : Slot) (x y : Site) : Prop :=
  ∀ i j : Fin (a.2+1), conjugate w (spin (x,a) i j) = spin (y,a) i j
def Sends (w : U) (a : Slot) (x y : Site) : Prop :=
  conjugate w (create (x,a)) = create (y,a) ∧ Spins w a x y

variable {x y : Site}

theorem exchange_spins (h : x ≠ y) (a : Slot) :
    ∃ w, LocalEven (∅,{(x,a),(y,a)}) w ∧ Spins w a x y ∧ Spins w a y x := by
  let R : Region := (∅,{(x,a),(y,a)})
  have d : (x,a) ≠ (y,a) := fun e ↦ h (congrArg Prod.fst e)
  let p := Table.spinTable (R := R) (x := (x,a)) (by simp [R])
  let q := Table.spinTable (R := R) (x := (y,a)) (by simp [R])
  have c : ∀ i j k l, Commute (p.E i j) (q.E k l) :=
    Boson.matrixUnit_commute level Fock d
  have b := fun i j k l ↦ (c k l i j).symm
  have sz : Fintype.card (Fin (level (x,a)+1) × Fin (level (y,a)+1)) = states R := by
    simp [states_eq,R,h]
  obtain ⟨w,l,e⟩ := (p.tensor q c).conjugator (q.tensor p b) sz
  refine ⟨w,⟨l,?_⟩,Table.tensor_left p q q p c b e,Table.tensor_right p q q p c b e⟩
  rw [IsEven,← regionParity_conjugate l,parity_bosonic (R := R) rfl,conjugate_one]

theorem exchange_slot (h : x ≠ y) (a : Slot) :
    ∃ w, LocalEven (atom a x ⊔ atom a y) w ∧ Sends w a x y ∧ Sends w a y x := by
  obtain ⟨u,l,p,q⟩ := Majorana.exchange (show (x,a) ≠ (y,a) from fun e ↦ h (congrArg Prod.fst e))
  obtain ⟨w,t,m,b⟩ := exchange_spins h a
  have f (i : Site) : conjugate w (create (i,a)) = create (i,a) :=
    t.fixes (S := Majorana.port (i,a)) (by simp [Majorana.port,Separate]) (create_mem (by simp [Majorana.port]))
  have g (i : Site) (j k : Fin (a.2+1)) : conjugate u (spin (i,a) j k) = spin (i,a) j k :=
    l.fixes (S := (∅,{(i,a)})) (by simp [Majorana.port,Separate]) (spin_mem (by simp) _ _)
  have e : atom a x ⊔ atom a y =
      (Majorana.port (x,a) ⊔ Majorana.port (y,a)) ⊔ (∅,{(x,a),(y,a)}) := by
    simp [atom,Majorana.port]
  rw [e]
  refine ⟨u*w,(l.mono le_sup_left).mul (t.mono le_sup_right),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [conjugate_mul,f,p]
  · intro i j
    rw [conjugate_mul,m i j]
    exact g _ i j
  · rw [conjugate_mul,f,q]
  · intro i j
    rw [conjugate_mul,b i j]
    exact g _ i j

end Relabel
end Onsiteability
