import Onsiteability.PassageClosed

/-! # Agreement at the intersection of old and new left and right supports -/

noncomputable section
namespace Onsiteability.Passage.Bridge
open Pentagon
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {p : Passage} {a b : Restriction B} {i t : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Reading s f a i) (y : p.Reading s f b t)
include h x

theorem on_deep (g : B) {z : U} {j : ℕ} (hj : j+2 ≤ 10) (hz : z.val ∈ localAlg (p.inside j)) :
    act (lifts a.disk (p.part C) g) z = act (b.disk g) z := by
  rw [lifts,h.change,← act_act,← act_act]
  exact Subtype.ext (direct_truncated (h.circuit g) (by omega : (j+1)+1 ≤ 10)
    ((x.disk g).deep (by decide) (by omega) hz))

include y in
theorem joint_agreement (g k : B) {z : U} (hz : p.Local 100 p.mid p.mid z) :
    let T := lifts a.disk (p.part C)
    act (F T (p.op b t) g k) z = act (H T g k) z := by
  have m : LocalEven (p.inside 0) z := LocalEven.mono hz (Finset.sup_mono p.joint_deep)
  have u : LocalEven ((p.deep 0).sup (b.cut.net p.D p.r f.cell)) z := by
    rw [y.cut,y.cell]
    exact m
  have s₁ : p.deep 0 ⊆ b.cut.inside := by rw [y.cut]; exact p.deep_sub _
  have sub : patch p.d.inside (p.deep 0) (p.r*p.r+p.r*p.r) ⊆ p.deep (0+1) := by
    have j : p.r*p.r+p.r*p.r = 2*(p.r*p.r) := (two_mul _).symm
    rw [j,deep,deep,← Nat.add_assoc]
    exact p.grow_sites _ (by decide) (by decide) _ _
  have s₂ : ∀ y ∈ patch b.cut.inside (p.deep 0) (p.r*p.r+p.r*p.r),
      y ∈ b.cut.belt p.D p.r → y ∈ b.cut.strip p.D p.r p.I.start p.I.length := by
    rw [y.cut]
    exact fun _ hv ↦ p.deep_strip (by decide : 0+1 ≤ 10) (sub hv)
  have s₃ : Disjoint (b.cut.ends p.D p.r p.I)
      (patch b.cut.inside (p.deep 0) (p.r*p.r+p.r*p.r)) := by
    rw [y.cut]
    exact (p.deep_disjoint (by decide : 0+1 ≤ 10)).mono_right sub
  have e := (IntervalChoice.patch_comparison y.agrees y.boundary y.factors g k s₁ s₂ s₃ u).1
  have v : (act (b.disk k) z).val ∈ localAlg (p.inside (0+1)) :=
    (y.disk k).deep (by decide) (by decide) m.1
  dsimp only
  rw [F,H,← act_act,← act_act,h.on_deep x (g*k) (by decide) m.1,
    h.on_deep x k (by decide) m.1,h.on_deep x g (by decide) v,act_act,act_act]
  exact e

include y in
theorem alternate_delta {L R : B → B → U}
    (hl : ∀ g k, p.Local 30 p.a p.mid (L g k)) (hr : ∀ g k, p.Local 30 p.mid p.b (R g k))
    (eq : ∀ g k, p.op b t g k = L g k * R g k) :
    let T := lifts a.disk (p.part C)
    delta T (p.op b t) t.leftPart = delta T (p.op b t) L := by
  funext g k m n
  have v := (y.factors.2.2 m n).2.2.2.symm.trans (eq m n)
  have u : (t.leftPart m n)⁻¹ * L m n = tailPart t m n * (R m n)⁻¹ := by
    have e := congrArg (fun z ↦ (t.leftPart m n)⁻¹ * z * (R m n)⁻¹) v
    simpa only [inv_mul_cancel,one_mul,← mul_assoc,mul_inv_cancel_right] using e.symm
  have l₁ := ((y.first m n).inv.raise (by decide : 1 ≤ 30)).mul (hl m n)
  have l₂ := ((y.last m n).raise (by decide : 1 ≤ 30)).mul (hr m n).inv
  rw [← u] at l₂
  exact difference_invariant (h.joint_agreement x y g k (l₁.both l₂ (by decide) (by decide)))

end Onsiteability.Passage.Bridge
