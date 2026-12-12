import Onsiteability.CurrentMap

/-! # The degree defect and the two endpoints of the degree associator -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L] {d : ℕ}
variable {e a b : G → Density.Rule L A} {c : G → G → Density.Rule L A}
  {F : Mask} {l h : ℤ}

def diskValue (F : Mask) (d : ℕ) (a b : G → Density.Rule L A) (g : G) (x : Config L) :=
  cutFlow F (sample d x (a g),sample d x (b g))

theorem sampled_curl (h : Degree.BlockLift d e a b c) (x : Config L) (g k : G) :
    sample d x (d₁ pull a g k) = diff ey (sample d x (c g k)) ∧
    sample d x (d₁ pull b g k) = -diff ex (sample d x (c g k)) := by
  obtain ⟨u,v⟩ := h.2 g k
  rw [eq_neg_of_add_eq_zero_left u,sub_eq_zero.mp v,map_neg,sample_diff,sample_diff,neg_neg]
  exact ⟨rfl,rfl⟩

theorem defect_current (h : Degree.BlockLift d e a b c) (F : Mask) (x : Config L) (g k : G) :
    diskValue F d a b k x - diskValue F d a b (g*k) x + diskValue F d a b g (k • x) =
      arcValue F (fun _ ↦ true) d x (c g k) := by
  have t : diskValue F d a b k x - diskValue F d a b (g*k) x + diskValue F d a b g (k • x) =
      cutFlow F (sample d x (d₁ pull a g k),sample d x (d₁ pull b g k)) := by
    simp only [diskValue,d₁,map_add,map_sub,sample_pull]
    rw [← map_sub,← map_add]
    rfl
  rw [t,(sampled_curl h x g k).1,(sampled_curl h x g k).2]
  funext i
  change boundary _ (clip _ (-diff ex (sample d x (c g k)))) _ = _
  have k' (f : Point → A) : clip (edge F ex) (-f) = (fun i ↦ -clip (edge F ex) f i) := by
    funext j
    cases e : edge F ex j <;> simp [clip,keep,e]
  rw [k',truncate]
  rfl

theorem arc_coboundary (F I : Mask) (d : ℕ) (x : Config L) (g j k : G) :
    arcValue F I d x (c j k) - arcValue F I d x (c (g*j) k) +
        arcValue F I d x (c g (j*k)) - arcValue F I d (k • x) (c g j) =
      arcValue F I d x (d₂ pull c g j k) := by
  rw [d₂,map_sub,map_add,map_sub,arc_pull]

theorem arc_degree {a₀ b₀ : G → Density.Rule L A}
    (u : Degree.Lifts e a₀ b₀ c) (o : L) (q : Column F l h) (p : l ≤ h)
    (d : ℕ) (x : Config L) (g j k : G) (i : Point) :
    arcValue F east d x (c j k) i - arcValue F east d x (c (g*j) k) i +
        arcValue F east d x (c g (j*k)) i - arcValue F east d (k • x) (c g j) i =
      (if i = lower l then Degree.strong o c g j k else 0) -
        (if i = upper h then Degree.strong o c g j k else 0) := by
  have t := congrFun (arc_coboundary (c := c) F east d x g j k) i
  rw [u.constant o] at t
  exact t.trans (endpoints q p _ i)

end Onsiteability.Plaquette
