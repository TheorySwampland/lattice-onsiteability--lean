import Onsiteability.RelativeMotion

/-! # Nested physical cores, periodic windows and lifted propagation -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {L r j k m q a b : ℕ} {D : Disk} {S A : Finset Site}
  {n : Site → Region} {u v w : U} {C H : Circuit}

theorem Disk.core_sub (D : Disk) (r : ℕ) : D.core r ⊆ D.sites 0 :=
  D.mono (by simp)

theorem Disk.core_anti (D : Disk) (h : a ≤ b) : D.core b ⊆ D.core a :=
  D.mono (neg_le_neg (by exact_mod_cast h))

theorem FitsDisk.down (h : FitsDisk D L r) (e : j ≤ r) : FitsDisk D L j := by
  obtain ⟨a,v,k⟩ := h
  exact ⟨a,v,by omega⟩

theorem FitsDisk.expand_core (h : FitsDisk D L r) (d : j ≤ r) (t : a+2*j ≤ b)
    {x y : Site} (hx : x ∈ D.core b) (hy : y ∈ torus L) (m : Near L j x y) :
    y ∈ D.core a := by
  have p := (h.down d).close (D.core_sub _ hx) hy m
  have g := Disk.expand (D := D) (t := -(b:ℝ)) hx p
  have s : (a:ℝ)+2*j ≤ b := by exact_mod_cast t
  exact D.mono (by linarith) g

theorem FitsDisk.near_core (h : FitsDisk D L r) (d : j ≤ r) (t : a+2*j ≤ b)
    {x : Site} (hx : x ∈ D.core b) : window L j x ⊆ D.core a := by
  intro y hy
  have pos : 0 < L := by obtain ⟨u,v,l⟩ := h; omega
  exact h.expand_core d t hx (window_subset pos _ _ hy) (near_of_window hy)

theorem Travels.cores (x : Travels n (torus L) L j u) (h : FitsDisk D L r) (d : j ≤ r)
    (t : a+2*j ≤ b) : Carries u ((D.core b).sup n) ((D.core a).sup n) := by
  have g (i) (hi : i ∈ D.core b) : Carries u (n i) ((D.core a).sup n) :=
    fun X hx ↦ localAlg_mono (Finset.sup_mono (h.near_core d t hi))
      (x.window (h.subset (D.core_sub _ hi)) _ hx)
  exact fun X hx ↦ localAlg_mono (Finset.sup_le fun _ _ ↦ le_rfl)
    (Carries.aggregate (n := n) (t := fun _ ↦ (D.core a).sup n) g _ hx)

theorem Mobile.keeps (h : Mobile n (torus L) L 0 u) (d : A ⊆ torus L) :
    Carries u (A.sup n) (A.sup n) :=
  Carries.aggregate (fun _ hi ↦ h.zero_at (Finset.Subset.refl _) (d hi))

theorem shared_core (fit : FitsDisk D L r) (geo : Separated n)
    (h : ValidCircuit n (torus L) L j C) (k : ValidCircuit n (torus L) L j H)
    (d : j ≤ r) (room : a ≤ 2*r) (e : cutoff (D.core a) C = cutoff (D.core a) H) :
    AgreesOn (value C) (value H) ((D.core (margin r)).sup n) := by
  have s : D.sites (-(2*r:ℝ)) ⊆ D.core a :=
    D.mono (neg_le_neg (by exact_mod_cast room))
  intro X hx
  rw [cutoff_on_disk geo fit s (h.widen d) hx,cutoff_on_disk geo fit s (k.widen d) hx,e]

theorem Disk.inner_patch (D : Disk) (t : a+2*j ≤ b) :
    patch A (D.core b) j ⊆ D.core a := by
  intro y hy
  obtain ⟨_,x,v,d⟩ := mem_patch.mp hy
  have s : (a:ℝ) + 2*j ≤ b := by exact_mod_cast t
  exact D.mono (by linarith) (Disk.expand (D := D) (t := -(b:ℝ)) v d)

theorem cut_stationary (h : Mobile n (torus L) L 0 w) (s : A ⊆ torus L)
    (q : AgreesOn u v (A.sup n)) : AgreesOn (act w u) (act w v) (A.sup n) := by
  intro X hx
  rw [conjugate_act,conjugate_act,q _ (h.inv.keeps s _ hx)]

end Onsiteability
