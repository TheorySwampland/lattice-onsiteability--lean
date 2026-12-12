import Onsiteability.SectionOffset
import Onsiteability.Plane

/-!
# The same restrictions and intervals for a new section

Use the actual action of p on all local operators in the physical core.
Use commutation with full disk parity for each even operand of the
interval calculus. The individual endpoint adjustments may be odd.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {F : Family G} {s : Section e} (t : Section e)
  {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B}

theorem PlaneValue.mul {g h : G} {X Y Z : Op} (hh : PlaneValue F h X Y)
    (hg : PlaneValue F g Y Z) (hF : Admissible e F) : PlaneValue F (g*h) X Z := by
  obtain ⟨n,hh⟩ := hh
  obtain ⟨m,hg⟩ := hg
  obtain ⟨k,_,hF⟩ := hF
  refine ⟨n+m+k,fun L hL ↦ ?_⟩
  have hn (t : ℕ) (ht : t ≤ n+m+k) : Compatible F.cell.q t L :=
    ⟨hL.1,ht.trans hL.2.1,hL.2.2⟩
  rw [← (hF L (hn k (by omega))).2.1,conjugate_mul,hh L (hn n (by omega)),hg L (hn m (by omega))]

theorem Admissible.local_kernel (hF : Admissible e F) {R : Region} {S : Finset Site}
    (hle : S.sup F.cell.net ≤ R) {X : Op} (hx : X ∈ localAlg (S.sup F.cell.net)) (b : Bit) :
    conjugate (kernelRep R b) X ∈ localAlg (S.sup F.cell.net) ∧
    PlaneValue F (e.inl b) X (conjugate (kernelRep R b) X) := by
  rcases bit_cases b with rfl | rfl
  · rw [map_one (kernelRep R),map_one e.inl,conjugate_one]
    obtain ⟨N,_,hv⟩ := hF
    exact ⟨hx,N,fun L hL ↦ by rw [(hv L hL).2.2.1,conjugate_one]⟩
  change conjugate (regionParity R) X ∈ _ ∧ PlaneValue F (parity e) X (conjugate (regionParity R) X)
  rw [regionParity_conjugate (localAlg_mono hle hx)]
  refine ⟨?_,hF.local_parity ⟨S,Set.subset_univ _,hx⟩⟩
  rw [← regionParity_conjugate hx]
  exact (regionParity_local _).ad_mem hx

namespace Restriction

def relift (s t : Section e) (a : Restriction B) (D : Disk) (r : ℕ) (c : Cell) : Restriction B :=
  ⟨a.cut,shiftedLifts s t (a.cut.inside.sup (a.cut.net D r c)) a.disk,a.boundary⟩

theorem Agrees.relift (h : a.Agrees D r F s) (he : Central e) (hF : Admissible e F) :
    (a.relift s t D r F.cell).Agrees D r F t := by
  refine ⟨h.1,fun g ↦ ⟨(h.2 g).1.times_parity _,fun X hx ↦ ?_⟩⟩
  have hl : (D.core r).sup F.cell.net ≤ a.cut.inside.sup (a.cut.net D r F.cell) :=
    Finset.sup_le fun _ hi ↦ Finset.le_sup_of_le (h.1.1 hi) le_sup_left
  obtain ⟨hm,hp⟩ := hF.local_kernel hl hx (offset s t g)
  change PlaneValue F (lift t g) X (conjugate (a.disk g * _) X)
  rw [conjugate_mul,offset_right s t he]
  exact hp.mul ((h.2 g).2 _ hm) hF

theorem Agrees.same_defect (h : a.Agrees D r F s) (he : Central e) (g k : B) :
    (a.relift s t D r F.cell).omegaBoundary D r F t g k = a.omegaBoundary D r F s g k :=
  offset_defect s t he (fun g ↦ (h.2 g).1.1.localEven) g k

theorem BoundaryValid.relift (h : a.BoundaryValid D r F s) (ha : a.Agrees D r F s)
    (he : Central e) : (a.relift s t D r F.cell).BoundaryValid D r F t := by
  intro g k
  rw [ha.same_defect t he]
  exact h g k

end Restriction

section Formula
variable (s : Section e) {R : Region} {U₀ : B → U} (hu : ∀ g, LocalEven R (U₀ g))
  {O L : B → B → U} {Γ : B → B → B → U}

include hu

theorem offset_act {u : U} (h : LocalEven R u) (g k : B) :
    act (shiftedLifts s t R U₀ g * shiftedLifts s t R U₀ k) u = act (U₀ g * U₀ k) u := by
  rw [shiftedLifts,shiftedLifts,interchange ((hu k).commutes_kernel _),
    act_ignore ((h.commutes_kernel _).mul_left (h.commutes_kernel _))]

theorem offset_delta (O : B → B → U) (hl : ∀ g k, LocalEven R (L g k)) :
    delta (shiftedLifts s t R U₀) O L = delta U₀ O L := by
  funext g h k m
  rw [delta,offset_act t s hu (hl k m),shiftedLifts,← mul_assoc (O g h),
    act_ignore ((hl k m).commutes_kernel _)]
  rfl

theorem offset_formulas (ho : ∀ g k, LocalEven R (O g k)) (hl : ∀ g k, LocalEven R (L g k))
    (hΓ : ∀ g k m, LocalEven R (Γ g k m)) :
    gamma (shiftedLifts s t R U₀) O = gamma U₀ O ∧
    delta (shiftedLifts s t R U₀) O L = delta U₀ O L ∧
    delta (shiftedLifts s t R U₀) O O = delta U₀ O O ∧
    nu (shiftedLifts s t R U₀) O L Γ = nu U₀ O L Γ := by
  refine ⟨?_,offset_delta t s hu O hl,offset_delta t s hu O ho,?_⟩
  · funext g h k
    rw [gamma,shiftedLifts,act_ignore ((ho h k).commutes_kernel _)]
    rfl
  · funext g h k m
    rw [nu,denominator,offset_delta t s hu O hl,offset_act t s hu (ho k m),numerator,
      shiftedLifts,act_ignore ((ho h k).commutes_kernel _),act_ignore ((hΓ h k m).commutes_kernel _)]
    rfl

end Formula
end Onsiteability
