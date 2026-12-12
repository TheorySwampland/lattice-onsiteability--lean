import Onsiteability.RecodeAction

/-!
# Transport of readout and scalar relations

Neither the labels, their periods, nor the supports of distinguishing
measurements change when a bosonic recoding acts separately at each site.
-/

noncomputable section
namespace Onsiteability

variable {w : U} {R S : Region} {I L : Type} [Fintype I]
  {n t : Site → Region} {N d m r : ℕ}

def Resolution.recode (p : Resolution R I) (hw : BosonChange w) (hc : Carries w R S) :
    Resolution S I where
  P i := conjugate w (p.P i)
  mem i := hc _ (p.mem i)
  even i := hw.preserves_even (p.even i)
  adj i := by rw [← map_star,p.adj]
  idem i := by rw [← map_mul,p.idem]
  orthogonal i j h := by rw [← map_mul,p.orthogonal i j h,map_zero]
  total := by rw [← map_sum,p.total,map_one]

def Readout.recode (p : Readout L I n N d m r) (hw : BosonChange w)
    (hc : ∀ i, Carries w (n i) (t i)) : Readout L I t N d m r where
  toResolution := p.toResolution.recode hw (Carries.aggregate (fun i _ ↦ hc i))
  label := p.label
  periodic := p.periodic
  test z i j he := by
    obtain ⟨Z,hz,ht,h₁,h₂⟩ := p.test z i j he
    exact ⟨conjugate w Z,Carries.aggregate (fun i _ ↦ hc i) _ hz,hw.preserves_even ht,
      (map_mul (conjugate w) _ _).symm.trans (congrArg (conjugate w) h₁),
      (map_mul (conjugate w) _ _).symm.trans ((congrArg (conjugate w) h₂).trans (map_zero _))⟩

namespace Texture
variable {G B : Type} [Group G] [Group B] [MulAction B L] {e : Extension G B}
  {s : Section e} {p : Readout L I n (d*m) d m r} {A V A' V' : G → U}
  {f : Square m → Address} {q : L → B} {a : B → Density.Rule L Angle}

omit [MulAction B L] in
theorem Modes.recode (h : Modes s q p V f) (hw : BosonChange w)
    (hc : ∀ i, Carries w (n i) (t i)) (hm : ∀ i, (n i).1 = (t i).1)
    (he : ∀ g, V' g = act w (V g)) :
    Modes s q (p.recode hw hc) V' f := by
  refine ⟨h.1,fun v ↦ ?_,fun g i v ↦ ?_⟩
  · have hs (D : Finset Site) : (D.sup n).1 = (D.sup t).1 := by
      induction D using Finset.induction_on with
      | empty => rfl
      | @insert i D _ ih => simp [Finset.sup_insert,hm,ih]
    rw [← hs]
    exact h.2.1 v
  · rw [he]
    exact hw.rotates (h.2.2 g i v)

theorem Monomial.recode (h : Monomial e p A V a) (hw : BosonChange w)
    (hc : ∀ i, Carries w (n i) (t i)) (ha : ∀ g, A' g = act w (A g))
    (hv : ∀ g, V' g = act w (V g)) :
    Monomial e (p.recode hw hc) A' V' a := by
  intro g
  obtain ⟨z,hz⟩ := h g
  refine ⟨z,fun i ↦ ?_⟩
  obtain ⟨j,hj,hm,he⟩ := hz i
  refine ⟨j,hj,?_,?_⟩
  · rw [hv,act_val]
    have hx := congrArg (conjugate w) hm
    simp only [map_mul] at hx
    exact hx
  · rw [ha,hv,act_val,act_val]
    have hx := congrArg (conjugate w) he
    simp only [map_mul,act_scale] at hx
    exact hx

end Texture
end Onsiteability
