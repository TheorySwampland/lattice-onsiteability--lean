import Onsiteability.ActiveExtension

/-!
# Ambient conjugation preserves a grid flow

The doubled implementation need only have bounded propagation on
the enlarged network. Its own flow cancels in the conjugation.
-/

noncomputable section
namespace Onsiteability.CircleNet
open Face Relabel

variable {s : CircleNet} {j m k b J L n N : ℕ} {w : ℝ} {u v : U}

theorem Step.ambient (h : s.Step (2*n*N) J w) (hw : 0 ≤ w) (room : 24*w ≤ s.period)
    (pn : 0 < n) (p : 0 < N) (g : Geometric s.n) (a : s.active = strip n N b)
    (bk : k+j ≤ b) (size : j+m+j ≤ J)
    (x : Mobile s.n (torus (2*n*N)) (2*n*N) m u)
    (l : LocalEven ((strip n N k).sup s.n) u)
    (y : Mobile s.n (torus (2*n*N)) (2*n*N) j v) :
    s.Range (act v u) w ∧ ∀ t, s.flow (act v u) w t = s.flow u w t := by
  let d := doubled_sep s.n (2*n*N)
  let z := s.replaceNet d
  have sub : s.active ⊆ torus (2*n*N) := a ▸ strip_sub pn p b
  have le (i) (hi : i ∈ torus (2*n*N)) := doubled_le g hi
  have q : 16*w ≤ s.period := by linarith
  have b' : strip n N (k+j) ⊆ s.active := by rw [a]; exact strip_mono bk
  have l₀ : LocalEven s.whole u :=
    l.mono (Finset.sup_mono ((strip_mono (Nat.le_add_right k j)).trans b'))
  have l₁ : LocalEven s.whole (act v u) :=
    (spread_strip pn p g.separated y l).mono (Finset.sup_mono b')
  have v₁ : Mobile s.n (torus (2*n*N)) (2*n*N) J (act v u) :=
    ((y.mul x).mul y.inv).widen size
  have v₀ := x.widen (by omega : m ≤ J)
  obtain ⟨r₀,e₀⟩ := h.extend_flow hw q sub v₀ l₀ d le
  obtain ⟨r₁,e₁⟩ := h.extend_flow hw q sub v₁ l₁ d le
  obtain ⟨W,t,f,e⟩ := localized_swap (k := k) pn p g y
  have r : z.Range W w := (h.replaceNet d).mobile le_rfl sub
    (t.mono (Finset.sup_mono b')) (f.widen (by omega))
  refine ⟨h.mobile le_rfl sub l₁ v₁,fun i ↦ ?_⟩
  have t₁ := r.flow_act r₀ hw room i
  rw [e u l] at t₁
  rw [← e₁,← e₀,← r₁.scale hw (by linarith : w ≤ 3*w)
    (by change 8*(3*w) ≤ s.period; linarith),t₁]

theorem Step.stable_circuit {t : Site → Region} {C : Circuit} {e : ℝ}
    (h : s.Step L J e) (p : 16*w ≤ s.period) (he : 0 ≤ e)
    (a : e ≤ w) (b : j ≤ J) (d : m ≤ J) (k : (m:ℝ)*e ≤ w)
    (g : Separated t) (le : ∀ i, s.n i ≤ t i) (sub : s.active ⊆ torus L)
    (l : LocalEven s.whole u) (x : Mobile s.n (torus L) L j u)
    (c : ValidCircuit t s.active L m C) (eq : value C = u) : s.Reads u w 1 := by
  have v := (h.shrink b).mobile a sub l x
  have z := ((h.replaceNet g).shrink d).reads_one he k
    (by change 9*w ≤ s.period; linarith) c
  rw [eq] at z
  exact ⟨l,v,fun y ↦ (v.extend_active l g (fun i _ ↦ le i) z.2.1
    (he.trans a) p y).symm.trans (z.2.2 y)⟩

end Onsiteability.CircleNet
