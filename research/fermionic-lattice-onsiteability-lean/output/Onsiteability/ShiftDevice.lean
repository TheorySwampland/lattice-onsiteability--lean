import Onsiteability.RimRecode

/-!
# A single allowed device realizing shifts for all divisors of a fixed size

A separate pair of bosons is used only to construct a change of coordinates.
Even for dimension one its tags differ from that of the final device.
-/

noncomputable section
namespace Onsiteability.Tangent
namespace Carrier

def device (D : ℕ) : Device := ⟨1,D-1⟩
def net (D : ℕ) (x : Site) := (device D).region x 1
def pure (d tag : ℕ) (x : Site) : Region := (∅,{(x,tag,d-1)})
def pair (d c : ℕ) := pure d 2 ⊔ pure c 3
def mode (x : Site) : Address := (x,1,0)

theorem geometric (D : ℕ) : Geometric (net D) := fun x ↦ (device D).located x 1
theorem pure_geo (d tag : ℕ) : Geometric (pure d tag) := by simp [Geometric,Located,pure]
theorem pair_geo (d c : ℕ) : Geometric (pair d c) := (pure_geo _ _).join (pure_geo _ _)

theorem split (D : ℕ) (x : Site) :
    net D x = Majorana.sites mode x ⊔ pure D 1 x := by
  simp [net,device,Device.region,Finset.range_one,Majorana.sites,Majorana.port,mode,pure]

theorem sep (D : ℕ) (c : Cell) (A B : Finset Site) :
    Disjoint (A.sup c.net) (B.sup (net D)) :=
  Finset.disjoint_sup_left.mpr fun _ _ ↦ Finset.disjoint_sup_right.mpr fun _ _ ↦
    Device.disjoint _ _ (Or.inr (by decide))

variable {d c n D : ℕ}

theorem size (p : 0 < d) (tag : ℕ) (x : Site) : states (pure d tag x) = d := by
  simp [states_eq,pure,level,Nat.sub_add_cancel p]

theorem swap (p : 0 < d) (q : 0 < c) (x : Site) :
    ∃ w : U, LocalEven (pair d c x ⊔ pure (d*c) 1 x) w ∧ w*w = 1 ∧
      Carries w (pair d c x) (pure (d*c) 1 x) ∧ Carries w (pure (d*c) 1 x) (pair d c x) := by
  have k : Disjoint (pure d 2 x) (pure c 3 x) := by simp [pure,Prod.disjoint_iff]
  have l : Disjoint (pair d c x) (pure (d*c) 1 x) := by simp [pair,pure,Prod.disjoint_iff]
  apply exchange_boson rfl rfl l
  rw [pair,Pi.sup_apply,states_sup k,size p,size q,size (Nat.mul_pos p q)]

theorem packed_shift (p : 0 < d) (q : 0 < c) (pn : 0 < n) (hn : threshold 8 ≤ n) :
    ∃ u, RimRealizes (geometric (d*c)) pn 1 u ((d:ℚ)^2) := by
  have t := pure_geo d 2
  obtain ⟨u,_,_,v,r,e⟩ := boson_shift t (fun _ ↦ rfl) (size p 2) pn hn
  have z : RimRealizes t pn 1 u ((d:ℚ)^2) := ⟨v,by simpa only [Nat.cast_one,mul_one] using And.intro r e⟩
  have y := z.extend hn (by decide) (pair_geo d c) (fun _ ↦ le_sup_left)
  let b := pair d c ⊔ pure (d*c) 1
  have g : Geometric b := (pair_geo d c).join (pure_geo _ _)
  obtain ⟨w,l,f,k⟩ := exchange_all (A := rim n) g.separated (fun i _ ↦ swap p q i)
  have a : ((rim n).sup b).1 = ∅ := by
    have h : (rim n).sup b ≤ (∅,((rim n).sup b).2) :=
      Finset.sup_le fun _ hi ↦ ⟨le_rfl,(Finset.le_sup (f := b) hi).2⟩
    exact le_bot_iff.mp h.1
  have hw : BosonChange w := ⟨f,_,l.mono ⟨a.le,le_rfl⟩⟩
  have v' := y.recode hn (pure_geo _ _) hw l k
  exact ⟨_,v'.extend hn (by decide) (geometric _) (fun x ↦ by rw [split]; exact le_sup_right)⟩

theorem divisor_shift (p : 0 < d) (q : 0 < D) (dv : d ∣ D)
    (pn : 0 < n) (hn : threshold 8 ≤ n) :
    ∃ u, RimRealizes (geometric D) pn 1 u ((d:ℚ)^2) := by
  obtain ⟨c,rfl⟩ := dv
  exact packed_shift p (Nat.pos_of_mul_pos_left q) pn hn

theorem half_shift (D : ℕ) (pn : 0 < n) (hn : threshold 8 ≤ n) :
    ∃ u, RimRealizes (geometric D) pn 1 u 2 := by
  have h : ∀ i, (mode i).1 = i := fun _ ↦ rfl
  obtain ⟨u,_,_,v,r,e⟩ := majorana_shift h pn hn
  have z : RimRealizes (Majorana.geometric h) pn 1 u 2 :=
    ⟨v,by simpa only [Nat.cast_one,mul_one] using And.intro r e⟩
  exact ⟨_,z.extend hn (by decide) (geometric D) (fun x ↦ by rw [split]; exact le_sup_left)⟩

end Carrier
end Onsiteability.Tangent
