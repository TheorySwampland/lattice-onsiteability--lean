import Onsiteability.MajoranaTwist

/-!
# Rotation signs on disjoint graded registers

The same-mode commutation is a consequence of conjugation. Distinct modes
can use different spin controls. The lifted sign law is valid for an
arbitrary normalized section of the central extension.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {V : G →* U} {x z y w : Address}

theorem LocalEven.commutes_c {R : Region} {u : U} (h : LocalEven R u)
    (hx : x ∉ R.1) : Commute u (majorana x) :=
  Subtype.ext (commute_external (S := ({x},∅)) (by simp [Separate,hx]) h.1 h.2
    (majorana_mem (by simp))).eq

theorem SpinTwist.c (h : SpinTwist V x z) (g : G) (a : Address) :
    Commute (majoranaTwist V x g) (majorana a) := (h g).commutes_c (by simp)

theorem SpinTwist.pair (h : SpinTwist V x z) (g : G) (a b : Address) :
    Commute (majoranaTwist V x g) (pairGate a b) :=
  (h.c g a).mul_right (h.c g b)

theorem SpinTwist.other (h : SpinTwist V x z) (hy : SpinTwist V y w)
    (hz : z ≠ w) (g k : G) : Commute (majoranaTwist V x g) (majoranaTwist V y k) :=
  (h g).commute (hy k) (by simp [Separate,hz])

theorem SpinTwist.self (h : SpinTwist V x z) (g k : G) :
    Commute (majoranaTwist V x g) (majoranaTwist V x k) := by
  have ha (b : G) : Commute (act (V b) (majorana x)) (majorana x) := by
    rw [← twist_mul_c]
    exact (h.c b x).mul_left (Commute.refl _)
  have hh := congrArg (act (V k)) (ha (k⁻¹ * g)).eq
  rw [act_mul,act_mul,act_act,← map_mul,mul_inv_cancel_left] at hh
  exact ((show Commute (act (V g) (majorana x)) (act (V k) (majorana x)) from hh).mul_right
    (ha g)).mul_left (h.c k x).symm

theorem SpinTwist.square (h : SpinTwist V x z) (g : G) :
    majoranaTwist V x g * majoranaTwist V x g = 1 := by
  have he := congrArg (act (V g)) (majorana_self x)
  rw [act_mul,act_one,← twist_mul_c,interchange (h.c g x).symm,majorana_self,mul_one] at he
  exact he

theorem SpinTwist.rotate (hy : SpinTwist V y w) (g : G) (a : Address) :
    act (V g) (pairGate a y) = majoranaTwist V a g * majoranaTwist V y g * pairGate a y := by
  rw [pairGate,act_mul,← twist_mul_c V a,← twist_mul_c V y,interchange (hy.c g a).symm]

theorem twist_lift (s : Section e) (he : Central e) {R : Region} (hv : Onsite e R V)
    (hx : x ∈ R.1) (g k : B) :
    act (V (lift s g)) (majoranaTwist V x (lift s k)) * majoranaTwist V x (lift s g) =
      phase (bitSign (omega s g k)) * majoranaTwist V x (lift s (g*k)) := by
  rw [twist_cocycle,lift_mul,(he.inl _ _).eq,← twist_cocycle,twist_kernel hv hx,
    act,(phase_central _ _).symm.eq,mul_inv_cancel_right]

theorem SpinTwist.extend {W : G →* U} {S : Region} (h : SpinTwist V x z)
    (hw : Onsite e S W) (hx : x ∉ S.1) (hc : ∀ g k, Commute (V g) (W k)) :
    SpinTwist (pairRep V W hc) x z := by
  intro g
  change LocalEven (∅,{z}) (act (V g * W g) (majorana x) * majorana x)
  rw [act_ignore ((hw.1 g).commutes_c hx)]
  exact h g

theorem SpinTwist.extend_left {W : G →* U} {S : Region} (h : SpinTwist V x z)
    (hw : Onsite e S W) (hx : x ∉ S.1) (hc : ∀ g k, Commute (W g) (V k)) :
    SpinTwist (pairRep W V hc) x z := by
  intro g
  change LocalEven (∅,{z}) (act (W g * V g) (majorana x) * majorana x)
  rw [(hc g g).eq,act_ignore ((hw.1 g).commutes_c hx)]
  exact h g

end Onsiteability
