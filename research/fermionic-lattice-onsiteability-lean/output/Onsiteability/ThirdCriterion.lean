import Onsiteability.UniformDegree

/-!
# Exactness of the third layer and actual even endpoint choices

This equivalence stops before the final four-phase test. Its forward
construction uses the specified input disk and boundary circuits. The
binary two-cochain may depend on the interval, but the enlarged disk
and its boundary circuits may not.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r R : ℕ} {a : Restriction B}

theorem Restriction.kill_third (he : Central e) (hd : D.Large R)
    (hR : beltBound (regularBound B r) ≤ R)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) :
    ∃ b : Restriction B, b.cut.inside = a.cut.inside ∧ b.boundary = a.boundary ∧
      (∀ g k, b.omegaBoundary D R F s g k = a.omegaBoundary D r F s g k) ∧
      b.Agrees D R F s ∧ b.BoundaryValid D R F s ∧
      ∀ I : Arc, D.Long R I → ∀ i : IntervalChoice B, i.Factors a D r I F.cell →
        ∀ χ : B → B → Bit, i.HasDegree a D r I F.cell (binaryBoundary χ) →
          ∃ j : IntervalChoice B, j.Factors b D R I F.cell ∧ j.EvenAssociators b D R I F.cell ∧
            j.EndpointSupport b D R I F.cell ∧ j.split = I.length/2 ∧ OddEndpoint.Room j R := by
  let m := regularBound B r
  have hm : m ≤ R := by have u : 2*m+6 ≤ R := (beltBound_clearance hR).2; omega
  obtain ⟨c,hc,ec,eq,u,v,w⟩ := OddEndpoint.uniform_degree he (hd.lower hm) le_rfl ha hb
  refine ⟨c.retained D m c.boundary,hc,ec,fun g k ↦
    (retained_omega hm g k).trans (eq g k),u.retained hm,v.retained hd hm,?_⟩
  intro I hI i hf χ hw
  have small := hI.lower hm
  obtain ⟨j,hj,_,hj'⟩ := w I small i hf _ hw _ small.midpoint.1 small.midpoint.2 χ
  have hj₀ : j.HasDegree c D m I F.cell (fun _ _ _ ↦ 1) := by
    intro g h k
    have t := hj' g h k
    dsimp only at t
    rcases bit_cases (binaryBoundary χ g h k) with f|f
    · rw [f,one_mul] at t
      exact t
    · rw [f,odd_sq] at t
      exact t
  obtain ⟨k,hk,g,x,_,_,ct,room⟩ := IntervalChoice.even_from_zero he hd hR hI u v hj hj₀
  exact ⟨k,hk,g,x,ct,room⟩

theorem third_iff_even (he : Central e) :
    (∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r F s ∧ a.BoundaryValid D r F s ∧
      ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Factors a D r I F.cell ∧
        ∃ χ : B → B → Bit, i.HasDegree a D r I F.cell (binaryBoundary χ)) ↔
    (∃ R : ℕ, 0 < R ∧ ∀ D : Disk, D.Large R → ∃ a : Restriction B,
      a.Agrees D R F s ∧ a.BoundaryValid D R F s ∧
      ∀ I : Arc, D.Long R I → ∃ i : IntervalChoice B, i.Factors a D R I F.cell ∧
        i.EvenAssociators a D R I F.cell ∧ i.EndpointSupport a D R I F.cell) := by
  constructor
  · rintro ⟨r,hr,H⟩
    let R := beltBound (regularBound B r)
    have h : r ≤ R := by
      have := (regularBound_spec B r).1
      have : 2*regularBound B r+6 ≤ R := (beltBound_clearance le_rfl).2
      omega
    refine ⟨R,by omega,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,hb,w⟩ := H D (hd.lower h)
    obtain ⟨b,_,_,_,u,v,t⟩ := Restriction.kill_third he hd le_rfl ha hb
    refine ⟨b,u,v,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,χ,hχ⟩ := w I (hI.lower h)
    obtain ⟨j,hj,g,x,_⟩ := t I hI i hf χ hχ
    exact ⟨j,hj,g,x⟩
  · rintro ⟨r,hr,H⟩
    refine ⟨r,hr,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,hb,w⟩ := H D hd
    refine ⟨a,ha,hb,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,hg,_⟩ := w I hI
    refine ⟨i,hf,fun _ _ ↦ 1,fun g h k ↦ ?_⟩
    simpa only [binaryBoundary,one_mul,inv_one] using hg.zero hI g h k

end Onsiteability
