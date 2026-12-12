import Onsiteability.MovedBelt

/-! # Two-sided finite propagation in the metric of the actual torus -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {L j k : ℕ} {x y z : Site} {t : Site → Region} {A : Finset Site} {u v : U}

theorem Near.refl (L j : ℕ) (x : Site) : Near L j x x :=
  ⟨0,by simp [close,shift]⟩

theorem Near.widen (a : Near L j x y) (e : j ≤ k) : Near L k x y :=
  let ⟨p,h⟩ := a
  ⟨p,h.1.trans e,h.2.trans e⟩

theorem Near.chain (a : Near L j x y) (b : Near L k y z) : Near L (j+k) x z := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,e⟩ := b
  refine ⟨q+p,?_⟩
  rw [shift_add,← add_assoc]
  apply close_add h
  simpa [close] using e

theorem close.moved (a : close j x y) (L : ℕ) (p : Site) :
    Near L j (Relabel.move L p x) (Relabel.move L p y) := by
  obtain ⟨i,hi⟩ := wrap_eq_add L (x+p)
  obtain ⟨k,hk⟩ := wrap_eq_add L (y+p)
  have d : shift L (k-i) = shift L k - shift L i := by simp [shift,mul_sub]
  have e : close j (x+p) (y+p) := by simpa [close] using a
  rw [hi,hk] at e
  refine ⟨k-i,?_⟩
  unfold Relabel.move
  rw [d]
  unfold close at e ⊢
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at e ⊢
  omega

def Travels (t : Site → Region) (A : Finset Site) (L j : ℕ) (u : U) : Prop :=
  ∀ x ∈ A, Carries u (t x) ((A.filter (Near L j x)).sup t)

structure Mobile (t : Site → Region) (A : Finset Site) (L j : ℕ) (u : U) : Prop where
  localEven : LocalEven (A.sup t) u
  forward : Travels t A L j u
  backward : Travels t A L j u⁻¹

theorem Travels.compose (a : Travels t A L j u) (b : Travels t A L k v) :
    Travels t A L (j+k) (u*v) := by
  intro x hx X hX
  let C := A.filter (Near L k x)
  let D := A.filter (Near L (j+k) x)
  have h (y) (hy : y ∈ C) : Carries u (t y) (D.sup t) := by
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hy
    have l : A.filter (Near L j y) ⊆ D := by
      intro z hz
      obtain ⟨n,d⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨n,by rw [add_comm]; exact e.chain d⟩
    exact fun Y hY ↦ localAlg_mono (Finset.sup_mono l) (a y m _ hY)
  rw [conjugate_mul]
  have z := Carries.aggregate (A := C) (n := t) (t := fun _ ↦ D.sup t) h _ (b x hx _ hX)
  exact localAlg_mono (Finset.sup_le (fun _ _ ↦ le_rfl)) z

theorem Mobile.mul (a : Mobile t A L j u) (b : Mobile t A L k v) :
    Mobile t A L (j+k) (u*v) := by
  refine ⟨a.localEven.mul b.localEven,a.forward.compose b.forward,?_⟩
  rw [mul_inv_rev,add_comm]
  exact b.backward.compose a.backward

theorem Mobile.inv (a : Mobile t A L j u) : Mobile t A L j u⁻¹ :=
  ⟨a.localEven.inv,a.backward,by rw [inv_inv]; exact a.forward⟩

theorem ValidCircuit.travels {C : Circuit} (h : ValidCircuit t A L j C) (g : Separated t) :
    Travels t A L (j*j) (value C) := by
  intro x hx X hX
  let F := fun i : ℕ ↦ A.filter (Near L (i*j) x)
  have m {a b : ℕ} (e : a ≤ b) : F a ⊆ F b := by
    intro y hy
    obtain ⟨u,l⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨u,l.widen (Nat.mul_le_mul_right _ e)⟩
  have cone : LightCone L j A A C.length F := by
    refine ⟨fun _ _ ↦ Finset.filter_subset _ _,fun i _ ↦ ⟨m (Nat.le_succ _),?_⟩⟩
    intro y hy z hz e
    have b := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨hz,?_⟩
    rw [Nat.succ_mul]
    exact b.chain e
  have z : x ∈ F 0 := Finset.mem_filter.mpr ⟨hx,Near.refl _ _ _⟩
  have q := circuit_lightCone g h.2 cone (localAlg_mono (Finset.le_sup z) hX)
  exact localAlg_mono (Finset.sup_mono (m h.1)) q.1

theorem ValidCircuit.mobile {C : Circuit} (h : ValidCircuit t A L j C) (g : Separated t) :
    Mobile t A L (j*j) (value C) := by
  refine ⟨h.local_value,h.travels g,?_⟩
  rw [← adjCircuit_value]
  exact h.adj.travels g

end Onsiteability
