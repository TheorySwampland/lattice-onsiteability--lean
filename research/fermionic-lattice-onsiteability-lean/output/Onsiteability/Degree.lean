import Onsiteability.SpatialChange

/-!
# The vertex parity obstruction and its independence from the lifts

Take coefficients in Z/2 for the vertex degrees. All lemmas here hold for
arbitrary abelian coefficients. They do not presume a choice of endpoint
associators. The comparison between a disk and this class is a separate step.
-/

noncomputable section
namespace Onsiteability.Density
namespace Degree

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L]

/-- A vertex cocycle of even total degree on every large torus. -/
def Laws (d : G → Rule L A) : Prop :=
  (∀ g h, d₁ pull d g h = 0) ∧
    ∃ M, ∀ n : ℕ, M ≤ n → ∀ x, Periodic n x → ∀ g, total n x (d g) = 0

/-- One spatial lift and its next descent, modulo constants. -/
def Lifts (d a b : G → Rule L A) (c : G → G → Rule L A) : Prop :=
  (∀ g, d g = dx (a g) + dy (b g)) ∧
    ∀ g h, ∃ r s : A,
      d₁ pull a g h + dy (c g h) = const L r ∧ d₁ pull b g h - dx (c g h) = const L s

def strong (o : L) (c : G → G → Rule L A) (g h k : G) : A :=
  evaluate (fun _ ↦ o) (d₂ pull c g h k)

/-- The degree-three cocycle is a coboundary of a constant degree-two cochain. -/
def StrongZero (c : G → G → Rule L A) : Prop :=
  ∃ t : G → G → A, ∀ g h k,
    d₂ pull c g h k = d₂ pull (fun i j ↦ const L (t i j)) g h k

variable (o : L) {d a b : G → Rule L A} {c : G → G → Rule L A}

include o in
theorem Laws.lifts (h : Laws d) : ∃ a b c, Lifts d a b c := by
  obtain ⟨h₁,M,hM⟩ := h
  choose a b hab using fun g ↦ (sum_zero_iff o (d g)).mp
    ⟨M,fun n hn x hx ↦ hM n hn x hx g⟩
  have hc (g i) : dx (d₁ pull a g i) + dy (d₁ pull b g i) = 0 := by
    have he : d = fun j ↦ div (move ex) (move ey) (a j) (b j) := funext hab
    have hz := h₁ g i
    rw [he,d₁_div pull (fun j ↦ pull_comm j ex) (fun j ↦ pull_comm j ey)] at hz
    exact hz
  choose c r s he using fun g i ↦ spatial_exact o (hc g i)
  exact ⟨a,b,c,hab,fun g i ↦ ⟨r g i,s g i,he g i⟩⟩

theorem Lifts.constant (h : Lifts d a b c) (g i j : G) :
    d₂ pull c g i j = const L (strong o c g i j) := by
  choose r s hs using h.2
  have he : d₁ pull b = fun i j ↦ const L (s i j) + dx (c i j) :=
    funext fun i ↦ funext fun j ↦ sub_eq_iff_eq_add.mp (hs i j).2
  have hh := d₂_d₁ pull mul_pull b g i j
  rw [he,d₂_add,d₂_const,d₂_end pull pull_dx] at hh
  apply derivative_constant o (a := -d₂ trivial s g i j)
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_right hh

theorem Lifts.cocycle (h : Lifts d a b c) (g i j k : G) :
    d₃ trivial (strong o c) g i j k = 0 := by
  have he := d₃_d₂ pull mul_pull c g i j k
  simp only [d₃,h.constant o,pull_const] at he
  have h' := congrArg (evaluate (fun _ ↦ o)) he
  simpa only [d₃,trivial,end_id,map_add,map_sub,evaluate_const,map_zero] using h'

theorem Lifts.test (h : Lifts d a b c) :
    StrongZero c ↔ ∃ t, ∀ g i j, strong o c g i j = d₂ trivial t g i j := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,fun g i j ↦ by rw [strong,ht,d₂_const,evaluate_const]⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,fun g i j ↦ by rw [h.constant o,ht,d₂_const]⟩

variable {a' b' : G → Rule L A} {c' : G → G → Rule L A}

include o in
theorem Lifts.change (h : Lifts d a b c) (h' : Lifts d a' b' c') :
    ∃ (v : G → Rule L A) (t : G → G → A), ∀ g i,
      c' g i - c g i = d₁ pull v g i + const L (t g i) := by
  have he (g) : dx (a' g - a g) + dy (b' g - b g) = 0 := by
    rw [map_sub,map_sub,sub_add_sub_comm,← h'.1,← h.1,sub_self]
  choose v r s hv using fun g ↦ spatial_exact o (he g)
  have hb : (fun g ↦ b' g - b g) = fun g ↦ const L (s g) + dx (v g) :=
    funext fun g ↦ sub_eq_iff_eq_add.mp (hv g).2
  let t := fun g i ↦ c' g i - c g i - d₁ pull v g i
  refine ⟨v,fun g i ↦ evaluate (fun _ ↦ o) (t g i),fun g i ↦ ?_⟩
  obtain ⟨_,z,_,hz⟩ := h.2 g i
  obtain ⟨_,w,_,hw⟩ := h'.2 g i
  have hc := congrArg (fun p ↦ d₁ pull p g i) hb
  have hs : d₁ pull (fun j ↦ const L (s j)) g i = const L (d₁ trivial s g i) := by
    simp only [d₁,trivial,end_id,map_add,map_sub,pull_const]
  rw [d₁_sub,d₁_add,hs,d₁_end pull pull_dx] at hc
  have ht : dx (t g i) = const L (d₁ trivial s g i - (w-z)) := by
    unfold t
    rw [map_sub,map_sub,map_sub (const (A:=A) L),map_sub (const (A:=A) L),← hw,← hz,
      ← sub_eq_iff_eq_add.mpr hc]
    abel
  rw [← derivative_constant o ht]
  unfold t
  abel

include o in
theorem Lifts.transfer (h : Lifts d a b c) (h' : Lifts d a' b' c') (hz : StrongZero c) :
    StrongZero c' := by
  obtain ⟨v,t,ht⟩ := h.change o h'
  obtain ⟨s,hs⟩ := hz
  refine ⟨fun i j ↦ s i j + t i j,fun g i j ↦ ?_⟩
  have he : (fun i j ↦ c' i j - c i j) = fun i j ↦ d₁ pull v i j + const L (t i j) :=
    funext fun x ↦ funext (ht x)
  have hx := congrArg (fun p ↦ d₂ pull p g i j) he
  rw [d₂_sub,d₂_add,d₂_d₁ pull mul_pull,zero_add,hs] at hx
  simp only [map_add (const L),d₂_add]
  exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)

include o in
theorem Lifts.strongZero_congr (h : Lifts d a b c) (h' : Lifts d a' b' c') :
    StrongZero c ↔ StrongZero c' := ⟨h.transfer o h',h'.transfer o h⟩

end Degree
end Onsiteability.Density
