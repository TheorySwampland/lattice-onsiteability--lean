import Onsiteability.SectorAdjust

/-!
# Choose one interval from a sector decomposition, computing the actual first part

The input P and H can be arbitrary even sector implementations. The
boundary circuit is not required to contain those implementations.
-/

noncomputable section
namespace Onsiteability
variable {D : Disk} {I : Arc} {r m : ℕ} {d : Cut} {c : Cell}
  {C : Circuit} {p q : U} {t : ℝ}
variable {B : Type} {a : Restriction B} {P H Q : B → B → U} {F G : B → B → B → U}

theorem Restriction.sector_factors (hd : D.Large r) (hi : D.Long r I)
    (room : 8*m*m ≤ r) (l : buffer r ≤ t) (h : t + buffer r ≤ I.length)
    (hb : ∀ g k, ValidCircuit (a.cut.net D r c) (a.cut.belt D r) 0 m (a.boundary g k))
    (first : ∀ g k, Implemented (a.cut.net D r c) (a.cut.sector D r (I.first t)) 0 r (P g k))
    (last : ∀ g k, Implemented (a.cut.net D r c) (a.cut.sector D r (I.last t)) 0 r (H g k))
    (outside : ∀ g k, LocalEven ((a.cut.sector D r (I.outside D)).sup (a.cut.net D r c)) (Q g k))
    (eq : ∀ g k, value (a.boundary g k) = Q g k * (P g k * H g k)) (F G : B → B → B → U) :
    ∃ i : IntervalChoice B, i.Factors a D r I c ∧ i.split = t ∧
      i.interval a D r I = (fun g k ↦ P g k * H g k) ∧
      i.leftPart = P ∧ (∀ g k, value (i.last g k) = H g k) ∧ i.gammaL = F ∧ i.gammaR = G := by
  choose A v x using first
  choose T w y using last
  have z (g k : B) : value (a.boundary g k) = Q g k * (value (A g k) * value (T g k)) := by
    rw [x,y,eq]
  choose L R p e using fun g k ↦ Cut.sector_adjust hd hi room
    ((buffer_pos r).le.trans l) (by linarith [buffer_pos r] : t ≤ I.length)
    (hb g k) (v g k) (w g k) (z g k) (outside g k)
  let i : IntervalChoice B := ⟨L,R,t,A,T,F,G,fun _ _ _ ↦ 1⟩
  refine ⟨i,⟨l,h,fun g k ↦ ⟨p g k,v g k,w g k,e g k⟩⟩,rfl,?_,funext fun g ↦ funext (x g),
    y,rfl,rfl⟩
  funext g k
  exact (e g k).trans (congrArg₂ (· * ·) (x g k) (y g k))

theorem Cut.sector_boundary {n : Site → Region} {u v z : U}
    (x : Implemented n (d.sector D r (I.first t)) 0 m u)
    (y : Implemented n (d.sector D r (I.last t)) 0 m v)
    (k : Implemented n (d.sector D r (I.outside D)) 0 m z) :
    Implemented n (d.belt D r) 0 (m+(m+m)) (z*(u*v)) := by
  obtain ⟨A,h,rfl⟩ := x
  obtain ⟨B,h',rfl⟩ := y
  obtain ⟨C,h'',rfl⟩ := k
  have a := h.enlarge (Finset.coe_subset.mpr (d.sector_sub D r _))
  have b := h'.enlarge (Finset.coe_subset.mpr (d.sector_sub D r _))
  have c := h''.enlarge (Finset.coe_subset.mpr (d.sector_sub D r _))
  exact ⟨_,c.chain (a.chain b),by rw [value_append,value_append]⟩

end Onsiteability
