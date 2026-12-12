import Onsiteability.SectorPatch

/-! # Three short sector circuits give one boundary and both interval factors -/

noncomputable section
namespace Onsiteability
variable {D : Disk} {I : Arc} {r m : ℕ} {d : Cut} {c : Cell}
  {C : Circuit} {p q : U} {t : ℝ}
variable {L j k : ℕ} {b : Blocking L} {W : Circuit}
variable {B : Type} {a : Restriction B} {P H Q : B → B → U} {n : Site → Region}

def Cut.Sectors (d : Cut) (D : Disk) (I : Arc) (t : ℝ) (n : Site → Region) (r m : ℕ)
    (P H Q : B → B → U) : Prop :=
  ∀ g h, Implemented n (d.sector D r (I.first t)) 0 m (P g h) ∧
    Implemented n (d.sector D r (I.last t)) 0 m (H g h) ∧
    Implemented n (d.sector D r (I.outside D)) 0 m (Q g h)

theorem Cut.Sectors.pull (x : (b.cut D).Sectors D I t (b.net c) m k P H Q)
    (hd : D.Large r) (room : m+8*(j*j) ≤ r) (hw : ValidCircuit (b.net c) (b.inside D) 0 j W) :
    (b.cut D).Sectors D I t ((b.cut D).net D r c) r (j+k+j)
      (pairIn (value W)⁻¹ P) (pairIn (value W)⁻¹ H) (pairIn (value W)⁻¹ Q) := by
  intro g h
  obtain ⟨a,b,c⟩ := x g h
  exact ⟨Blocking.sector_implemented hd room hw a,Blocking.sector_implemented hd room hw b,
    Blocking.sector_implemented hd room hw c⟩

theorem Cut.Sectors.build (x : d.Sectors D I t n r m P H Q) :
    ∃ C : B → B → Circuit, ∀ g h, ValidCircuit n (d.belt D r) 0 (m+(m+m)) (C g h) ∧
      value (C g h) = Q g h * (P g h * H g h) := by
  choose C t using fun g h ↦ Cut.sector_boundary (x g h).1 (x g h).2.1 (x g h).2.2
  exact ⟨C,t⟩

theorem Cut.Sectors.interval (x : d.Sectors D I t (d.net D r c) r m P H Q)
    (hd : D.Large r) (hi : D.Long r I) (l : buffer r ≤ t) (h : t + buffer r ≤ I.length)
    (room : 8*(m+(m+m))*(m+(m+m)) ≤ r) (e : a.cut = d)
    (hb : ∀ g k, ValidCircuit (d.net D r c) (d.belt D r) 0 (m+(m+m)) (a.boundary g k) ∧
      value (a.boundary g k) = Q g k * (P g k * H g k)) (F G : B → B → B → U) :
    ∃ i : IntervalChoice B, i.Factors a D r I c ∧ i.split = t ∧
      i.interval a D r I = (fun g k ↦ P g k * H g k) ∧
      i.leftPart = P ∧ (∀ g k, value (i.last g k) = H g k) ∧ i.gammaL = F ∧ i.gammaR = G := by
  subst d
  have le : m ≤ r := by nlinarith
  refine a.sector_factors hd hi room l h (fun g k ↦ (hb g k).1) ?_ ?_ ?_ (fun g k ↦ (hb g k).2) F G
  · intro g k
    obtain ⟨C,v,z⟩ := (x g k).1
    exact ⟨C,v.widen le,z⟩
  · intro g k
    obtain ⟨C,v,z⟩ := (x g k).2.1
    exact ⟨C,v.widen le,z⟩
  intro g k
  obtain ⟨C,v,z⟩ := (x g k).2.2
  rw [← z]
  exact v.local_value

end Onsiteability
