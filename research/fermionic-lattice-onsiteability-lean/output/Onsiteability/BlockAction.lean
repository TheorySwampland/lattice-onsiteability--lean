import Onsiteability.MajoranaDegree

/-!
# Exact block degrees under products, inverse and stationary reference

A grading-preserving normalizer can reverse the sign of local parity.
That sign cancels in the conjugation defining the degree.
-/

noncomputable section
namespace Onsiteability
open Density.Texture Cut

theorem EndDegree.stationary {u w : U} {R : Region} {b : Bit} (h : EndDegree R u b)
    (p : Preserves w) (n : Normalizes w R) : EndDegree R (act w u) b := by
  have q : act (act w (regionParity R)) (act w u) = phase (bitSign b) * act w u := by
    rw [← Pentagon.act_interchange,h,phase_act phase phase_central]
  rcases n.sign p with e|e
  · rwa [show act w (regionParity R) = regionParity R from Subtype.ext e] at q
  have y : act w (regionParity R) = regionParity R * phase (-1) := by
    rw [phase_negative,mul_neg,mul_one]
    exact Subtype.ext e
  rwa [y,act_ignore (phase_central _ _)] at q

variable {ι : Type} [Fintype ι] {K : ι → Region} {u v w : U} {a b : ι → F₂}

structure BlockAction (K : ι → Region) (u : U) (a : ι → F₂) : Prop where
  localEven : LocalEven (Finset.univ.sup K) u
  normalizes : ∀ i, Normalizes u (K i)
  degree : ∀ i, EndDegree (K i) u (Multiplicative.ofAdd (a i))

namespace BlockAction

theorem mul (h : BlockAction K u a) (p : BlockAction K v b) : BlockAction K (u*v) (a+b) :=
  ⟨h.localEven.mul p.localEven,fun i ↦ (h.normalizes i).mul (p.normalizes i),
    fun i ↦ (h.degree i).mul (p.degree i)⟩

theorem inv (h : BlockAction K u a) : BlockAction K u⁻¹ a := by
  refine ⟨h.localEven.inv,fun i ↦ (h.normalizes i).inv,fun i ↦ ?_⟩
  have t := (h.degree i).inv
  change EndDegree _ _ (Multiplicative.ofAdd (-(a i))) at t
  rwa [neg_bit] at t

theorem conjugated (h : BlockAction K u a) (p : IsEven w.val)
    (q : ∀ i, Normalizes w (K i)) : BlockAction K (act w u) a :=
  ⟨(Carries.family (t := K) (I := Finset.univ) (fun i _ ↦ (q i).carries)).act_even p h.localEven,
    fun i ↦ ((q i).mul (h.normalizes i)).mul (q i).inv,
    fun i ↦ (h.degree i).stationary (preserves_even p) (q i)⟩

theorem unique (h : BlockAction K u a) (p : BlockAction K u b) : a = b :=
  funext fun i ↦ congrArg Multiplicative.toAdd ((h.degree i).unique (p.degree i))

theorem word {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {K : T → Region} {f : T → Address} (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (m : ∀ i, f i ∈ (K i).1) (x y : T) (a : Texture.Edges T) :
    BlockAction K (Texture.unit x y f a) (Texture.incidence x y a) :=
  ⟨Texture.unit_local m x y a,Texture.unit_normalizes d m x y a,Texture.unit_degree d m x y a⟩

theorem paired (h : BlockAction K u a) (k : BlockAction K v a) :
    BlockAction K (u*v⁻¹) 0 := by
  have p := h.mul k.inv
  rwa [show a+a = 0 from funext fun i ↦ bit_plus (a i)] at p

end BlockAction
end Onsiteability
