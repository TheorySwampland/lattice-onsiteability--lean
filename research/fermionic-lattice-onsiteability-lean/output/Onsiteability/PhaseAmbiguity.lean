import Onsiteability.FourCocycle

/-!
# All ambiguity from the same interval representative

Allow different half circuits, split points and endpoint factorizations.
Hold the entire interval operator for every pair fixed.
-/

noncomputable section
namespace Onsiteability

theorem separated_factor_phase {R S : Region} {a b u v : U}
    (s : Disjoint R S) (ha : LocalEven R a) (hb : LocalEven S b)
    (hu : LocalEven R u) (hv : LocalEven S v) (eq : a*b = u*v) :
    ∃! z : Phase, u = phase z * a ∧ v = phase z⁻¹ * b := by
  obtain ⟨z,hz⟩ := scalar_unitary_of_empty
    (factor_difference ha hb hu hv eq (disjoint_iff.mp s).le)
  have e : u = phase z * a := by
    rw [(phase_central z a).eq,← hz,mul_inv_cancel_left]
  refine ⟨z,⟨e,?_⟩,fun y hy ↦ phase_injective (mul_right_cancel (hy.1.symm.trans e))⟩
  apply mul_left_cancel (a := u)
  rw [← eq,e,rephase_product phase phase_central]

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i j : IntervalChoice B} {a : Restriction B} {c : Cell}

theorem associator_phase (hd : D.Large r) (hI : D.Long r I)
    (h : i.interval a D r I = j.interval a D r I)
    (p : i.EvenAssociators a D r I c) (q : j.EvenAssociators a D r I c) :
    ∃! b : B → B → B → Phase, j.gammaL = rephase phase b i.gammaL ∧
      j.gammaR = rephase phase (fun x y z ↦ (b x y z)⁻¹) i.gammaR := by
  have f (x y z : B) := p.pair hd x y z
  have g (x y z : B) := q.pair hd x y z
  have data (x y z : B) := separated_factor_phase (a.cut.separate_endpoints c hI)
    (f x y z).1 (f x y z).2.1 (g x y z).1 (g x y z).2.1 (by
      rw [← (f x y z).2.2,← (g x y z).2.2,h])
  choose b hb using fun x y z ↦ (data x y z).exists
  refine ⟨b,⟨funext fun x ↦ funext fun y ↦ funext fun z ↦ (hb x y z).1,
    funext fun x ↦ funext fun y ↦ funext fun z ↦ (hb x y z).2⟩,?_⟩
  rintro w ⟨u,v⟩
  funext x y z
  exact (data x y z).unique (by rw [u,v]; exact ⟨rfl,rfl⟩) (hb x y z)

theorem four_change (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hf' : j.Factors a D r I F.cell)
    (eq : i.interval a D r I = j.interval a D r I)
    (p : i.EvenAssociators a D r I F.cell) (q : j.EvenAssociators a D r I F.cell) :
    ∃ b : B → B → B → Phase, j.gammaL = rephase phase b i.gammaL ∧
      j.gammaR = rephase phase (fun x y z ↦ (b x y z)⁻¹) i.gammaR ∧
      ∀ g h k l, j.four a D r I g h k l = phase (d3 b g h k l) * i.four a D r I g h k l := by
  obtain ⟨b,⟨e₁,e₂⟩,_⟩ := associator_phase hd hI eq p q
  have z := delta_split hd hI ha hb hf hf' eq
  unfold deltaL at z
  rw [eq] at z
  refine ⟨b,e₁,e₂,fun g h k l ↦ ?_⟩
  unfold four
  rw [eq,e₁,nu_eq_of_delta i.gammaL z]
  exact nu_rephase phase phase_central _ _ _ _ _ _ _ _ _

end IntervalChoice
end Onsiteability
