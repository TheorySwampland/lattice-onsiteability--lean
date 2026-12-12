import Onsiteability.PeriodicGrid
import Onsiteability.TextureClass
import Onsiteability.CurlRotation

/-!
# Reading the phase from periodic input labels

The finite operators and the infinite-lattice density are evaluated on
literally the same periodic configuration. This bridges the unitary word
and the two spatial lifts without a change of cocycle representative.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density Density.Texture

variable {L B G : Type} [Group B] [Group G] [MulAction B L]
  {e : Extension G B} {n : ℕ} [NeZero n]

def sample (w : Config L) (a : Bits L) (v : Square n) : F₂ :=
  evaluate (translate (rep v) w) a

theorem sample_diff {w : Config L} (hw : Density.Periodic n w) (z : Site) (a : Bits L)
    (v : Square n) :
    sample w (diff z a) v = step (reduce n z) (sample w a) v := by
  have he : translate z (translate (rep v) w) = translate (rep (v + reduce n z)) w := by
    obtain ⟨k,hk⟩ := rep_offset v z
    funext i
    simp only [translate,hk]
    rw [add_right_comm (rep v + z),period_shift hw k,add_assoc]
  rw [sample,diff_eval,he]
  rfl

omit [NeZero n] in
theorem sample_pull (w : Config L) (a : Bits L) (g : B) (v : Square n) :
    sample w (pull g a) v = sample (g • w) a v := rfl

variable (s : Section e) (q : L → B) (χ : B → B → Bit)

/-- The classical field controlling the two edge families. -/
def assignment (w : Config L) (i : Edge (Square n)) : F₂ :=
  sample w (edge q χ (if i.1 then ey else ex)) i.2

omit [MulAction B L] in
theorem sample_curl {w : Config L} (hw : Density.Periodic n w) (v : Square n) :
    sample w (curl q χ) v = incidence (X n) (Y n) (assignment q χ w) v := by
  change sample w (diff ey (edge q χ ex)) v + sample w (diff ex (edge q χ ey)) v = _
  rw [sample_diff hw,sample_diff hw,step,step,sub_eq_add_neg,sub_eq_add_neg,neg_bit,neg_bit,
    add_comm (sample _ _ (_ + _)),add_comm (sample _ _ (_ + _))]
  rfl

variable {χ}

theorem assignment_shift (hq : ∀ g a, q (g • a) = g * q a) (hχ : OddEndpoint.Closed χ)
    {w : Config L} (hw : Density.Periodic n w) (g : B) :
    assignment q χ w =
      assignment q χ (g • w) + gradient (X n) (Y n) (sample w (point q χ g)) := by
  funext i
  have hs (p : Point) (v : Square n) : sample (g • w) (edge q χ p) v =
      sample w (edge q χ p) v + step (reduce n p) (sample w (point q χ g)) v := by
    rw [← sample_pull,edge_pull q hq hχ,← sample_diff hw]
    rfl
  obtain ⟨b,v⟩ := i
  cases b <;> simp only [assignment,gradient,Pi.add_apply,Bool.false_eq_true,↓reduceIte,X,Y,
    hs,add_assoc,bit_plus,add_zero]

theorem block_total {w : Config L} (hw : Density.Periodic n w) (g : B) :
    blockSign (X n) (Y n) (assignment q χ w) (assignment q χ (g • w))
      (sample w (point q χ g)) (sample w (point q (omega s) g)) =
    total n w (sigma q χ (omega s) g) := by
  rw [blockSign,squarePhase,← Finset.sum_add_distrib,← Finset.sum_add_distrib,total_square]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have he : sample w (diff ey (point q χ g)) = step (Y n) (sample w (point q χ g)) :=
    funext (sample_diff hw ey _)
  rw [← sample_curl q χ hw,← he,X,← sample_diff hw ex,← sample_diff hw ex]
  rfl

theorem periodic_column (he : ∀ g a, q (g • a) = g * q a) (hχ : OddEndpoint.Closed χ)
    {w : Config L} (hw : Density.Periodic n w) (hn : 2 ≤ n)
    {f : Square n → Address} (hf : Function.Injective f) {P : Op} {V : U}
    (g : B) (ht : ∀ v, Rotates P V (majorana (f v)) (coeff (omega s) g (q (w (rep v))))) :
    OnColumn P (V * unit (X n) (Y n) f (assignment q χ w))
      (phase (total n w (density s q χ g)).toMul *
        (unit (X n) (Y n) f (assignment q χ (g • w)) * V)) := by
  obtain ⟨hx,hy,hxy,ho⟩ := axes hn
  have ht' (v : Square n) : Rotates P V (majorana (f v)) (sample w (point q (omega s) g) v) := by
    simp only [sample,eval_point,translate,add_zero]
    exact ht _
  have hc := unit_column _ _ hf hx hy hxy ho ht' (assignment_shift q he hχ hw g)
  have hs : total n w (density s q χ g) = sign (total n w (sigma q χ (omega s) g)) := by
    rw [total_square,total_square,map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [block_total s q hw] at hc
  rw [hs]
  exact hc

end Onsiteability.Texture
