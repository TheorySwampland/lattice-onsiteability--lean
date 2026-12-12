import Onsiteability.Normalize

/-!
# Independence from the chosen representative of a phase density

Two densities with the same phase on all sufficiently large tori up to
configuration-independent constants admit exactly the same strong test.
The correction works for arbitrary abelian coefficients.
-/

noncomputable section
namespace Onsiteability.Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L]
  {d d' : G → Rule L A} (o : L)

theorem d₁_add (f h : G → Rule L A) (g j : G) :
    d₁ pull (fun i ↦ f i + h i) g j = d₁ pull f g j + d₁ pull h g j := by
  simp only [d₁,map_add]
  abel

theorem Lifts.divergence {a b : G → G → Rule L A} {c : G → G → G → Rule L A}
    (hd : Lifts d a b c) (u v : G → Rule L A) :
    Lifts (fun i ↦ d i + div (move ex) (move ey) (u i) (v i))
      (fun g h ↦ a g h + d₁ pull u g h) (fun g h ↦ b g h + d₁ pull v g h) c := by
  constructor
  · intro g h
    rw [d₁_add,hd.1,d₁_div pull (fun i ↦ pull_comm i ex) (fun i ↦ pull_comm i ey),
      div,div,div,map_add,map_add]
    abel
  · intro g h k
    rw [d₂_add,d₂_add,d₂_d₁ pull mul_pull,d₂_d₁ pull mul_pull,add_zero,add_zero]
    exact hd.2 _ _ _

include o in
theorem StrongTrivial.transfer (h : StrongTrivial d) (he : ∀ g, Flat (d' g - d g)) :
    StrongTrivial d' := by
  obtain ⟨z,a,b,c,hd,hz⟩ := h
  choose u v h₁ using fun g ↦ (flat_iff o _).mp (he g)
  let w := fun g ↦ evaluate (fun _ ↦ o) (d' g - d g)
  have hf : recenter d' (fun i ↦ z i + w i) =
      fun i ↦ recenter d z i + div (move ex) (move ey) (u i) (v i) := by
    funext i
    have hh : d' i - d i = const L (w i) + div (move ex) (move ey) (u i) (v i) := h₁ i
    rw [recenter,recenter,map_add,sub_eq_iff_eq_add.mp hh]
    abel
  refine ⟨fun i ↦ z i + w i,fun g h ↦ a g h + d₁ pull u g h,
    fun g h ↦ b g h + d₁ pull v g h,c,?_,hz⟩
  rw [hf]
  exact hd.divergence u v

include o in
theorem strongTrivial_congr (he : ∀ g, Flat (d' g - d g)) :
    StrongTrivial d ↔ StrongTrivial d' := by
  refine ⟨fun h ↦ h.transfer o he,fun h ↦ h.transfer o (fun g ↦ ?_)⟩
  obtain ⟨n,hn⟩ := he g
  refine ⟨n,fun m hm x y hx hy ↦ ?_⟩
  have hxy := hn m hm x y hx hy
  rw [total_sub,total_sub] at hxy ⊢
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hxy).trans (neg_sub _ _))

end Onsiteability.Density
