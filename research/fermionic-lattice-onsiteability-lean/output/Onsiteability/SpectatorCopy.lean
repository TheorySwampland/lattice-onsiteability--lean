import Onsiteability.StripFlow

/-!
# Disjoint copies for comparing a cut before and after ambient conjugation

The second addresses are formal spectators for an index identity only.
Each original site and its copy count as one site in the doubled net.
-/

noncomputable section
namespace Onsiteability.Relabel
open scoped Classical

def keys (R : Region) : Finset Slot := (R.1 ∪ R.2).image Prod.snd

def other (L : ℕ) (x : Site) : Site := (x.1+L,x.2)
def pairSites (L : ℕ) (x : Site) : Finset Site := {x,other L x}
def twin (t : Site → Region) (L : ℕ) (x : Site) := total {other L x} (keys (t x))
def doubled (t : Site → Region) (L : ℕ) (x : Site) :=
  if x ∈ torus L then total (pairSites L x) (keys (t x)) else ⊥

variable {x y : Site} {L : ℕ} {t : Site → Region} {A B : Finset Site} {K J : Finset Slot}

theorem other_out (h : x ∈ torus L) : other L x ∉ torus L := by
  rw [torus,Finset.mem_product,mem_segment] at h
  rw [torus,Finset.mem_product,mem_segment]
  unfold other
  dsimp only
  omega

theorem total_apart (h : Disjoint A B) (K J : Finset Slot) :
    Disjoint (total A K) (total B J) :=
  Finset.disjoint_sup_left.mpr fun _ _ ↦ Finset.disjoint_sup_right.mpr fun _ _ ↦
    Finset.disjoint_sup_left.mpr fun _ ax ↦ Finset.disjoint_sup_right.mpr fun _ by' ↦
      apart (Or.inl (fun e ↦ Finset.disjoint_left.mp h ax (e.symm ▸ by')))

theorem doubled_sep (t : Site → Region) (L : ℕ) : Separated (doubled t L) := by
  intro x y e
  rw [doubled,doubled]
  split
  · next hx =>
    split
    · next hy =>
      apply total_apart
      have a : other L x ≠ y := fun z ↦ other_out hx (z.symm ▸ hy)
      have b : other L y ≠ x := fun z ↦ other_out hy (z.symm ▸ hx)
      have c : other L x ≠ other L y := by
        intro h
        apply e
        simpa [other,Prod.ext_iff] using h
      simp [pairSites,Ne.symm e,Ne.symm a,b,Ne.symm c]
    · exact disjoint_bot_right
  · exact disjoint_bot_left

theorem key_le (m : x ∈ A) {a : Slot} (h : a ∈ K) : atom a x ≤ total A K :=
  (Finset.le_sup (f := atom a) m).trans (Finset.le_sup (f := fun b ↦ A.sup (atom b)) h)

theorem below (g : Geometric t) (m : x ∈ A) : t x ≤ total A (keys (t x)) := by
  constructor
  · rintro ⟨y,a⟩ ha
    have h : y = x := (g x).1 _ ha
    subst y
    have e : a ∈ keys (t x) := Finset.mem_image_of_mem Prod.snd (Finset.mem_union_left _ ha)
    exact (key_le m e).1 (Finset.mem_singleton_self _)
  · rintro ⟨y,a⟩ ha
    have h : y = x := (g x).2 _ ha
    subst y
    have e : a ∈ keys (t x) := Finset.mem_image_of_mem Prod.snd (Finset.mem_union_right _ ha)
    exact (key_le m e).2 (Finset.mem_singleton_self _)

theorem doubled_le (g : Geometric t) (h : x ∈ torus L) : t x ≤ doubled t L x := by
  rw [doubled,ite_eq_left h]
  exact below g (Finset.mem_insert_self ..)

theorem twin_fresh (g : Geometric t) (a : x ∈ torus L) (b : y ∈ torus L) :
    Disjoint (t x) (twin t L y) :=
  (total_apart (show Disjoint ({x} : Finset Site) {other L y} by
    simp [show x ≠ other L y from fun e ↦ other_out b (e ▸ a)]) _ _).mono_left
      (below g (Finset.mem_singleton_self _))

theorem copy_site (g : Geometric t) (h : x ∈ torus L) :
    ∃ w, LocalEven (doubled t L x) w ∧ Carries w (t x) (twin t L x) := by
  let i : ↥(pairSites L x) := ⟨x,by simp [pairSites]⟩
  let j : ↥(pairSites L x) := ⟨other L x,by simp [pairSites]⟩
  obtain ⟨w,l,b⟩ := per_slot (keys (t x)) (Equiv.swap i j)
  have p (a) (ha : a ∈ keys (t x)) : Sends w a x (other L x) := by
    have z := b a ha i
    rw [Equiv.swap_apply_left] at z
    exact z
  rw [doubled,ite_eq_left h]
  have a : localAlg (t x) ≤ (localAlg (twin t L x)).comap (conjugate w).toStarAlgHom := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ (⟨⟨y,a⟩,hy,rfl⟩|⟨⟨y,a⟩,hy,r,s,rfl⟩)
    · have e : y = x := (g x).1 _ hy
      subst y
      have z : a ∈ keys (t x) := Finset.mem_image_of_mem Prod.snd (Finset.mem_union_left _ hy)
      change conjugate w (create (x,a)) ∈ localAlg (twin t L x)
      rw [(p _ z).1]
      exact create_mem ((key_le (Finset.mem_singleton_self _) z).1 (Finset.mem_singleton_self _))
    · have e : y = x := (g x).2 _ hy
      subst y
      have z : a ∈ keys (t x) := Finset.mem_image_of_mem Prod.snd (Finset.mem_union_right _ hy)
      change conjugate w (spin (x,a) r s) ∈ localAlg (twin t L x)
      rw [(p _ z).2 r s]
      exact spin_mem ((key_le (Finset.mem_singleton_self _) z).2 (Finset.mem_singleton_self _)) _ _
  exact ⟨w,l,fun _ hx ↦ a hx⟩

end Onsiteability.Relabel
