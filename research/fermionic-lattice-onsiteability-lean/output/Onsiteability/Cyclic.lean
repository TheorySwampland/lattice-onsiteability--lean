import Onsiteability.Strong
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.BigOperators.Fin

/-!
# Explicit primitives in even degree for cyclic groups

The cyclic resolution in Mathlib computes the abstract cohomology groups.
Here we need primitives on the particular inhomogeneous cochains of a
lattice descent. We integrate the last argument around the finite cycle.
No normalization of the cochains is required.
-/

noncomputable section
namespace Onsiteability.Density.Cyclic
open Finset

variable {G A : Type} [Group G] [Fintype G] [AddCommGroup A]
  {x : G} (hx : ∀ g, ∃ n : ℕ, x ^ n = g)

include hx in
theorem integrate (f : G → A) (hf : ∑ g, f g = 0) (a : A) :
    ∃ u : G → A, u x = a ∧ ∀ g, u (g*x) = u g + f g := by
  let S := fun n : ℕ ↦ ∑ i ∈ range n, f (x^i)
  have hp : 0 < orderOf x := orderOf_pos _
  let σ := fun i : Fin (orderOf x) ↦ x ^ i.val
  have hs : Function.Bijective σ := by
    constructor
    · intro i j he
      have he' := pow_inj_mod.mp (show x ^ i.val = x ^ j.val from he)
      rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he'
      exact Fin.ext he'
    · intro g
      obtain ⟨n,rfl⟩ := hx g
      exact ⟨⟨n % orderOf x, Nat.mod_lt _ hp⟩,pow_mod_orderOf x n⟩
  have hsum : S (orderOf x) = 0 := by
    unfold S
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Equiv.sum_comp (Equiv.ofBijective σ hs) f).trans hf
  have he (k : ℕ) : S (orderOf x + k) = S k := by
    rw [show S (orderOf x + k) = S (orderOf x) +
      ∑ i ∈ range k, f (x ^ (orderOf x + i)) from sum_range_add _ _ _, hsum, zero_add]
    simp only [pow_add, pow_orderOf_eq_one, one_mul]
    rfl
  have hre (n k : ℕ) : S (n + orderOf x * k) = S n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc, Nat.add_comm _ (orderOf x), he, ih]
  have hm (n : ℕ) : S n = S (n % orderOf x) := by
    have h := hre (n % orderOf x) (n / orderOf x)
    rwa [Nat.mod_add_div] at h
  choose t ht using hx
  have hu (g : G) : S (t (g*x)) = S (t g) + f g := by
    have eq : t (g*x) % orderOf x = (t g + 1) % orderOf x :=
      pow_inj_mod.mp (by rw [ht,pow_succ,ht])
    rw [hm,eq,← hm]
    unfold S
    rw [sum_range_succ,ht]
  refine ⟨fun g ↦ S (t g) + (a - S (t x)), ?_, ?_⟩
  · change S (t x) + (a - S (t x)) = a
    abel
  · intro g
    change S (t (g*x)) + (a - S (t x)) = S (t g) + (a - S (t x)) + f g
    rw [hu]
    abel

include hx in
omit [Fintype G] [AddCommGroup A] in
theorem constant_of_right {u : G → A} (hu : ∀ g, u (g*x) = u g) (g : G) :
    u g = u x := by
  obtain ⟨n,rfl⟩ := hx g
  induction n with
  | zero => simpa only [pow_zero,one_mul] using (hu 1).symm
  | succ n ih => rw [pow_succ,hu,ih]

include hx in
theorem primitive₂ (root : ∀ a : A, ∃ b, Fintype.card G • b = a)
    (w : G → G → A) (hw : ∀ g h k, d₂ trivial w g h k = 0) :
    ∃ b : G → A, ∀ g h, d₁ trivial b g h = w g h := by
  obtain ⟨a,ha⟩ := root (∑ g, w g x)
  have hs : ∑ g, (a - w g x) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,ha,sub_self]
  obtain ⟨b,hb,hb'⟩ := integrate hx _ hs a
  refine ⟨b,fun g h ↦ ?_⟩
  have he (k) : d₁ trivial b k x = w k x := by
    rw [d₁,trivial,end_id,hb,hb']
    abel
  have hp (k) : (d₁ trivial b g (k*x) - w g (k*x)) = d₁ trivial b g k - w g k := by
    calc
      _ = (d₁ trivial b g k - w g k) +
          (d₂ trivial (d₁ trivial b) g k x - d₂ trivial w g k x) := by
        simp only [d₂,trivial,end_id,he]
        abel
      _ = _ := by rw [d₂_d₁ trivial (fun _ _ ↦ (one_mul _).symm),hw,sub_self,add_zero]
  have hh := constant_of_right hx (u := fun k ↦ d₁ trivial b g k - w g k) hp h
  exact sub_eq_zero.mp (hh.trans (sub_eq_zero.mpr (he g)))

/-- Summing a four-cocycle over its penultimate argument gives a two-cocycle. -/
theorem lower (x : G) {f : G → G → G → G → A}
    (hf : ∀ g h k l m, d₄ trivial f g h k l m = 0) (g h k : G) :
    d₂ trivial (fun a b ↦ ∑ t, f a b t x) g h k = 0 := by
  have he (t) := hf g h k t x
  have hs := sum_congr (s₁ := (univ : Finset G)) rfl (fun t _ ↦ he t)
  simp only [d₄,trivial,end_id,sum_sub_distrib,sum_add_distrib,sum_const_zero] at hs
  have h₁ : ∑ t, f g h (k*t) x = ∑ t, f g h t x :=
    Equiv.sum_comp (Equiv.mulLeft k) (fun t ↦ f g h t x)
  have h₂ : ∑ t, f g h k (t*x) = ∑ t, f g h k t :=
    Equiv.sum_comp (Equiv.mulRight x) (f g h k)
  rw [h₁,h₂,add_sub_cancel_right] at hs
  exact hs

omit [Fintype G] in
theorem plain_d₄_d₃ (c : G → G → G → A) (g h k l m : G) :
    d₄ trivial (d₃ trivial c) g h k l m = 0 := by
  simp only [d₄,d₃,trivial,end_id,mul_assoc]
  abel

/-- An explicit ordinary three-cochain with the required coboundary. -/
theorem primitive₄ [IsCyclic G] (root : ∀ a : A, ∃ b, Fintype.card G • b = a)
    (f : G → G → G → G → A) (hf : ∀ g h k l m, d₄ trivial f g h k l m = 0) :
    ∃ c : G → G → G → A, ∀ g h k l, f g h k l = d₃ trivial c g h k l := by
  classical
  obtain ⟨x,hx'⟩ := IsCyclic.exists_monoid_generator (α := G)
  have hx : ∀ g, ∃ n : ℕ, x^n = g := fun g ↦ (Submonoid.mem_powers_iff g x).mp (hx' g)
  obtain ⟨b,hb⟩ := primitive₂ hx root _ (lower x hf)
  let r := fun g (h : G) ↦ if h = 1 then b g else 0
  have hr (g) : ∑ h, r g h = b g := by simp [r]
  let w := fun g h k ↦ r h k - r (g*h) k + r g (h*k) - f g h k x
  have hw (g h) : ∑ k, w g h k = 0 := by
    have he : ∑ k, r g (h*k) = ∑ k, r g k := Equiv.sum_comp (Equiv.mulLeft h) (r g)
    unfold w
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,he,hr,hr,hr,← hb g h,d₁,trivial,end_id,sub_self]
  choose c hc hc' using fun g h ↦ integrate hx (w g h) (hw g h) (r g h)
  have hg (g h k) : d₃ trivial c g h k x = f g h k x := by
    rw [d₃,trivial,end_id,hc,hc,hc,hc']
    unfold w
    abel
  refine ⟨c,fun g h k l ↦ ?_⟩
  let u := fun t ↦ f g h k t - d₃ trivial c g h k t
  have hi (t) : u (t*x) = u t := by
    unfold u
    calc
      _ = u t + (d₄ trivial f g h k t x - d₄ trivial (d₃ trivial c) g h k t x) := by
        simp only [u,d₄,trivial,end_id,hg]
        abel
      _ = u t := by rw [hf, plain_d₄_d₃, sub_self, add_zero]
  exact sub_eq_zero.mp ((constant_of_right hx hi l).trans (sub_eq_zero.mpr (hg g h k).symm))

end Onsiteability.Density.Cyclic
