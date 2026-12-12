import Onsiteability.Anchor

/-!
# Exactness at the two positive spatial degrees, modulo constants

The coefficient group can have torsion. First anchor the horizontal
differences. In a divergence-free pair the anchored vertical component
is invariant under a vertical translation and zero on the background.
A primitive of the vertical component then determines the horizontal
component up to a constant. No assumptions on a diagonal symmetry enter.
-/

noncomputable section
namespace Onsiteability.Density

variable {L A : Type} [AddCommGroup A]

def dx : End (Rule L A) := move ex - 1
def dy : End (Rule L A) := move ey - 1

theorem dx_dy : Commute (dx (L := L) (A := A)) dy :=
  ((move_comm _ _).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

@[simp] theorem dx_const (a : A) : dx (const L a) = 0 := by
  rw [dx,end_sub,move_const,end_id,sub_self]

@[simp] theorem dy_const (a : A) : dy (const L a) = 0 := by
  rw [dy,end_sub,move_const,end_id,sub_self]

theorem derivative_constant (o : L) {f : Rule L A} {a : A} (h : dx f = const L a) :
    f = const L (evaluate (fun _ ↦ o) f) := by
  have eq := congrArg (evaluate (fun _ : Point ↦ o)) h
  have ht : translate ex (fun _ ↦ o) = fun _ ↦ o := rfl
  rw [dx,end_sub,end_id,map_sub,evaluate_move,ht,sub_self,evaluate_const] at eq
  rw [← eq, map_zero, dx, end_sub, end_id, sub_eq_zero] at h
  exact east.invariant_constant o f h

/-- A cycle is a spatial curl plus two constants. -/
theorem spatial_exact (o : L) {u v : Rule L A} (hd : dx u + dy v = 0) :
    ∃ (w : Rule L A) (a b : A), u + dy w = const L a ∧ v - dx w = const L b := by
  obtain ⟨i,hi⟩ := east.slab u
  obtain ⟨j,hj⟩ := east.slab v
  let n := max i j
  have hu := hi.mono (le_max_left i j)
  have hv := hj.mono (le_max_right i j)
  have h : move ey (east.pick o n v) = east.pick o n v := by
    have he := congrArg (east.pick o n) hd
    have hdx : east.pick o n (dx u) = 0 := east.pick_difference o hu
    rw [map_add, map_zero, hdx, zero_add, dy, end_sub, end_id, map_sub,
      east.pick_move o _ (p := ey) rfl, sub_eq_zero] at he
    exact he
  have h0 := north.invariant_constant o _ h
  rw [east.pick_zero, map_zero] at h0
  obtain ⟨w,hw⟩ := east.pick_decompose o hv
  change v = const L _ + east.pick o n v + dx w at hw
  rw [h0, add_zero] at hw
  have hx : dx (u + dy w) = 0 := by
    rw [hw, map_add, dy_const, zero_add] at hd
    rw [map_add, commute_at dx_dy]
    exact hd
  exact ⟨w,_,_, derivative_constant o (hx.trans (map_zero (const L)).symm),
    sub_eq_iff_eq_add.mpr hw⟩

variable {G : Type} [Group G]

theorem d₂_d₁ {M : Type} [AddCommGroup M] (ρ : G → End M)
    (hr : ∀ g h, ρ (g*h) = ρ h * ρ g) (d : G → M) (g h k : G) :
    d₂ ρ (d₁ ρ d) g h k = 0 := by
  simp only [d₂,d₁,hr,end_mul,mul_assoc,map_sub,map_add]
  abel

theorem pull_dx [MulAction G L] (g : G) :
    Commute (pull (L := L) (A := A) g) dx := (pull_comm _ _).sub_right (Commute.one_right _)

theorem pull_dy [MulAction G L] (g : G) :
    Commute (pull (L := L) (A := A) g) dy := (pull_comm _ _).sub_right (Commute.one_right _)

variable [MulAction G L]

/-- The entire second step of the lift follows from the first divergence. -/
theorem lift_exists (o : L) {d : G → Rule L A} {a b : G → G → Rule L A}
    (hd : ∀ g h, d₁ pull d g h = div (move ex) (move ey) (a g h) (b g h)) :
    ∃ c, Lifts d a b c := by
  have he (g h k) : dx (d₂ pull a g h k) + dy (d₂ pull b g h k) = 0 := by
    have hfun : d₁ pull d = fun i j ↦ dx (a i j) + dy (b i j) := funext fun i ↦ funext (hd i)
    have hh := d₂_d₁ pull mul_pull d g h k
    rw [hfun, d₂_add, d₂_end pull pull_dx, d₂_end pull pull_dy] at hh
    exact hh
  choose c r s hc using fun g h k ↦ spatial_exact o (he g h k)
  exact ⟨c,hd,fun g h k ↦ ⟨r g h k,s g h k,hc g h k⟩⟩

end Onsiteability.Density
