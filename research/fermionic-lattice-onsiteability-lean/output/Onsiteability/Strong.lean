import Onsiteability.Spatial

/-!
# The scalar strong class is well defined for the specified density

The two spatial lifts imply that the final coboundary is constant in the
labels. Replacing either lift can only change this constant cocycle by the
coboundary of a constant cochain, without a choice of translation-invariant
group contraction. This is an algebraic comparison within the scalar model.
-/

noncomputable section
namespace Onsiteability.Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L]

def trivial (_ : G) : End A := 1

theorem d₂_const (s : G → G → A) (g h k : G) :
    d₂ pull (fun i j ↦ const L (s i j)) g h k = const L (d₂ trivial s g h k) := by
  simp only [d₂,trivial,end_id,map_sub,map_add,pull_const]

theorem d₃_const (s : G → G → G → A) (g h k l : G) :
    d₃ pull (fun i j w ↦ const L (s i j w)) g h k l = const L (d₃ trivial s g h k l) := by
  simp only [d₃,trivial,end_id,map_sub,map_add,pull_const]

theorem d₃_add {M : Type} [AddCommGroup M] (ρ : G → End M)
    (a b : G → G → G → M) (g h k l : G) :
    d₃ ρ (fun i j w ↦ a i j w + b i j w) g h k l = d₃ ρ a g h k l + d₃ ρ b g h k l := by
  simp only [d₃, map_add]
  abel

theorem d₃_dx (c : G → G → G → Rule L A) (g h k l : G) :
    d₃ pull (fun i j w ↦ dx (c i j w)) g h k l = dx (d₃ pull c g h k l) := by
  simp only [d₃,map_add,map_sub,commute_at (pull_dx l)]

/-- Last group coboundary with the same input-label convention as d₃. -/
def d₄ {M : Type} [AddCommGroup M] (ρ : G → End M) (c : G → G → G → G → M)
    (g h k l m : G) : M :=
  c h k l m - c (g*h) k l m + c g (h*k) l m - c g h (k*l) m +
    c g h k (l*m) - ρ m (c g h k l)

theorem d₄_d₃ (c : G → G → G → Rule L A) (g h k l m : G) :
    d₄ pull (d₃ pull c) g h k l m = 0 := by
  simp only [d₄,d₃,mul_assoc,mul_pull,end_mul,map_sub,map_add]
  abel

variable {d : G → Rule L A} {a b : G → G → Rule L A}
  {c : G → G → G → Rule L A} (o : L)

/-- The candidate four-cocycle read off at a constant field. -/
def strong (c : G → G → G → Rule L A) (g h k l : G) : A :=
  evaluate (fun _ ↦ o) (d₃ pull c g h k l)

theorem Lifts.constant (hd : Lifts d a b c) (g h k l : G) :
    d₃ pull c g h k l = const L (strong o c g h k l) := by
  choose r s hs using hd.2
  have he : d₂ pull b = fun i j w ↦ const L (s i j w) + dx (c i j w) :=
    funext fun i ↦ funext fun j ↦ funext fun w ↦ sub_eq_iff_eq_add.mp (hs i j w).2
  have hh := d₃_d₂ pull mul_pull b g h k l
  rw [he, d₃_add, d₃_const, d₃_dx] at hh
  apply derivative_constant o (a := -d₃ trivial s g h k l)
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_right hh

theorem Lifts.cocycle (hd : Lifts d a b c) (g h k l m : G) :
    d₄ trivial (strong o c) g h k l m = 0 := by
  have h := d₄_d₃ c g h k l m
  simp only [d₄, hd.constant o, pull_const] at h
  have he := congrArg (evaluate (fun _ ↦ o)) h
  simpa only [d₄,trivial,end_id,map_add,map_sub,evaluate_const,map_zero] using he

theorem Lifts.strongZero_iff (hd : Lifts d a b c) :
    StrongZero c ↔ ∃ t, ∀ g h k l, strong o c g h k l = d₃ trivial t g h k l := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,fun g h k l ↦ by rw [strong,ht,d₃_const,evaluate_const]⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,fun g h k l ↦ by rw [hd.constant o,ht,d₃_const]⟩

variable {a' b' : G → G → Rule L A} {c' : G → G → G → Rule L A}

include o in
theorem Lifts.change (hd : Lifts d a b c) (hd' : Lifts d a' b' c') :
    ∃ (v : G → G → Rule L A) (t : G → G → G → A), ∀ g h k,
      c' g h k - c g h k = d₂ pull v g h k + const L (t g h k) := by
  have he (g h) : dx (a' g h - a g h) + dy (b' g h - b g h) = 0 := by
    have hx : dx (a' g h) + dy (b' g h) = dx (a g h) + dy (b g h) :=
      (hd'.1 g h).symm.trans (hd.1 g h)
    rw [map_sub,map_sub,sub_add_sub_comm,hx,sub_self]
  choose v r s hv using fun g h ↦ spatial_exact o (he g h)
  have hb : (fun g h ↦ b' g h - b g h) = fun g h ↦ const L (s g h) + dx (v g h) :=
    funext fun g ↦ funext fun h ↦ sub_eq_iff_eq_add.mp (hv g h).2
  let t := fun g h k ↦ c' g h k - c g h k - d₂ pull v g h k
  refine ⟨v, fun g h k ↦ evaluate (fun _ ↦ o) (t g h k), fun g h k ↦ ?_⟩
  obtain ⟨_,z,_,hz⟩ := hd.2 g h k
  obtain ⟨_,w,_,hw⟩ := hd'.2 g h k
  have hc := congrArg (fun p ↦ d₂ pull p g h k) hb
  rw [d₂_sub, d₂_add, d₂_const, d₂_end pull pull_dx] at hc
  have ht : dx (t g h k) = const L (d₂ trivial s g h k - (w-z)) := by
    change d₂ pull b g h k - dx (c g h k) = const L z at hz
    change d₂ pull b' g h k - dx (c' g h k) = const L w at hw
    unfold t
    rw [map_sub, map_sub, map_sub (const (A := A) L), map_sub (const (A := A) L), ← hw, ← hz,
      ← sub_eq_iff_eq_add.mpr hc]
    abel
  rw [← derivative_constant o ht]
  unfold t
  abel

include o in
theorem Lifts.strongZero_transfer (hd : Lifts d a b c) (hd' : Lifts d a' b' c')
    (hz : StrongZero c) : StrongZero c' := by
  obtain ⟨v,t,ht⟩ := hd.change o hd'
  obtain ⟨s,hs⟩ := hz
  refine ⟨fun i j w ↦ s i j w + t i j w,fun g h k l ↦ ?_⟩
  have he : (fun i j w ↦ c' i j w - c i j w) =
      fun i j w ↦ d₂ pull v i j w + const L (t i j w) :=
    funext fun i ↦ funext fun j ↦ funext (ht i j)
  have hx := congrArg (fun p ↦ d₃ pull p g h k l) he
  rw [d₃_sub, d₃_add, d₃_d₂ pull mul_pull, zero_add, hs] at hx
  simp only [map_add (const L),d₃_add]
  exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)

include o in
theorem Lifts.strongZero_congr (hd : Lifts d a b c) (hd' : Lifts d a' b' c') :
    StrongZero c ↔ StrongZero c' :=
  ⟨hd.strongZero_transfer o hd',hd'.strongZero_transfer o hd⟩

end Onsiteability.Density
