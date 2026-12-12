import Onsiteability.SectorProgram

/-!
# Lift one admissible physical disk and interval back to prescribed sector values

The calculated operators supply the defect product and the three implementations.
The actual cutoff, its adjustment, both physical factors and the disk lift
are chosen in this proof.
-/

noncomputable section
namespace Onsiteability.Blocking

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {L r j k : ℕ} {b : Blocking L} {f : Family G} {Y : B → U}
  {D : Disk} {v : Site → G →* U} {w : U} {C : B → B → Circuit}
variable {W : Circuit} {l m n : ℕ} {I : Arc} {t : ℝ} {P H Q : B → B → U}

def sectorCost (j n : ℕ) : ℕ := (j+n+j)+((j+n+j)+(j+n+j))

theorem sector_reading (hd : D.Large (margin r)) (fit : FitsDisk D L r)
    (hb : b.Bounded r) (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    (phys : ∀ g, ValidCircuit f.cell.net (torus L) L k (f.volume L g))
    (plane : ∀ g X, X ∈ localAlg ((D.core (margin r)).sup f.cell.net) →
      PlaneValue f g X (conjugate (f.op L g) X))
    (hw : ValidCircuit (b.net f.cell) (torus L) L j W) (room : j+(k+1) ≤ r)
    (a : ∀ g, Implemented (b.net f.cell) (b.inside D) 0 l (Y g)) (hl : l ≤ r)
    (law : ∀ g X, X ∈ localAlg ((patch (b.inside D) (D.core (margin r)) (j*j)).sup
      (b.net f.cell)) → conjugate (Y g) X = conjugate (act (value W)
        (f.op L (lift s g) * b.product v (lift s g))) X)
    (hi : D.Long (margin r) I) (l₁ : buffer (margin r) ≤ t) (l₂ : t+buffer (margin r) ≤ I.length)
    (hm : m+8*(j*j) ≤ margin r) (hn : 8*sectorCost j n*sectorCost j n ≤ margin r)
    (pieces : (b.cut D).Sectors D I t (b.net f.cell) m n P H Q)
    (eq : ∀ g h, defect s (regionParity ((b.inside D).sup (b.net f.cell))) Y g h =
      Q g h * (P g h * H g h)) (F G₀ : B → B → B → U) :
    let w := value (cutoff (b.inside D) W)
    ∃ (Z : G →* U) (u : Restriction B) (i : IntervalChoice B),
      Onsite e (b.bulkReg D (margin r)) Z ∧ u.cut = b.cut D ∧
      u.Agrees D (margin r) f s ∧ u.BoundaryValid D (margin r) f s ∧
      i.Factors u D (margin r) I f.cell ∧ i.split = t ∧
      raisedLift s w u.disk Z = Y ∧
      pairIn w (i.interval u D (margin r) I) = (fun g k ↦ P g k * H g k) ∧
      pairIn w i.leftPart = P ∧ (∀ g k, act w (value (i.last g k)) = H g k) ∧
      i.gammaL = tripleIn w⁻¹ F ∧ i.gammaR = tripleIn w⁻¹ G₀ := by
  let w := value (cutoff (b.inside D) W)
  have wx := fit.cut (b.inside_subset D) hw (by omega)
  have x := pieces.pull hd hm wx
  obtain ⟨C,hC⟩ := x.build
  have le : sectorCost j n ≤ margin r := by nlinarith
  have y (g h : B) : ValidCircuit (b.net f.cell) ((b.cut D).belt D (margin r)) 0 (margin r)
      (C g h) ∧ value (C g h) = act w⁻¹
        (defect s (regionParity ((b.inside D).sup (b.net f.cell))) Y g h) := by
    refine ⟨((hC g h).1.grow (fun x _ ↦ b.cut_net_le f.cell D x)).widen le,?_⟩
    rw [eq,act_mul,act_mul]
    exact (hC g h).2
  obtain ⟨Z,u,z,c,e,q,t₁,v⟩ := calculated_disk hd fit hb hv phys plane hw room a hl law y
  obtain ⟨i,fi,sp,vi,li,ri,fl,fr⟩ := x.interval hd hi l₁ l₂ hn c (by rw [e]; exact hC)
    (tripleIn w⁻¹ F) (tripleIn w⁻¹ G₀)
  refine ⟨Z,u,i,z,c,q,t₁,fi,sp,v,?_,?_,?_,fl,fr⟩
  · rw [vi]
    funext g k
    simp only [pairIn,act_mul,act_act,mul_inv_cancel,one_act]
  · rw [li]
    funext g k
    simp only [pairIn,act_act,mul_inv_cancel,one_act]
  intro g k
  rw [ri,pairIn,act_act,mul_inv_cancel,one_act]

end Onsiteability.Blocking
