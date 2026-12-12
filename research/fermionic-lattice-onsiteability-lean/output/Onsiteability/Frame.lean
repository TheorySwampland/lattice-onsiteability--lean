import Onsiteability.Ray

/-!
# Ordered products of one-register matrix units

In different registers only the *diagonal* units need to commute with the
other entries. This is enough for the mixed fermionic occupation basis:
no unjustified exchange of two odd operators is used.
-/

noncomputable section
namespace Onsiteability

/-- Local matrix units. Off-diagonal entries of different registers need
not commute. -/
structure Frame {ι : Type} (S : ι → Type) [∀ i, Fintype (S i)] where
  E : ∀ i, S i → S i → Op
  left : ∀ i a b, E i a a * E i a b = E i a b
  orth : ∀ i a b, a ≠ b → E i a a * E i b b = 0
  source : ∀ i a b, star (E i a b) * E i a b = E i b b
  target : ∀ i a b, E i a b * star (E i a b) = E i a a
  total : ∀ i, ∑ a, E i a a = 1
  commute : ∀ i j, i ≠ j → ∀ a b c, Commute (E i a a) (E j b c)

namespace Frame

variable {ι : Type} {S : ι → Type} [∀ i, Fintype (S i)]
  (m : Frame S) (l : List ι) (a b : ∀ i, S i)

/-- The product in the stated order. -/
def word : Op := (l.map fun i ↦ m.E i (a i) (b i)).prod

@[simp] theorem nil : m.word [] a b = 1 := rfl
@[simp] theorem cons (i : ι) : m.word (i::l) a b = m.E i (a i) (b i) * m.word l a b := rfl

theorem diag_star (i : ι) (c : S i) : star (m.E i c c) = m.E i c c := by
  have h := congrArg star (m.target i c c)
  rw [star_mul, star_star, m.target] at h
  exact h.symm

theorem comm_tail {i : ι} (hi : i ∉ l) (c : S i) :
    Commute (m.E i c c) (m.word l a b) :=
  Commute.list_prod_right _ _ fun _ hu ↦ by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    exact m.commute i j (fun he ↦ hi (he.symm ▸ hj)) c _ _

theorem diag_comm_tail {i : ι} (hi : i ∉ l) (c d : S i) :
    Commute (m.word l a a) (m.E i c d) :=
  Commute.list_prod_left _ _ fun _ hu ↦ by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    exact m.commute j i (fun he ↦ hi (he ▸ hj)) _ c d

theorem target_word (hl : l.Nodup) :
    m.word l a b * star (m.word l a b) = m.word l a a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    simp only [cons,star_mul]
    rw [mul_assoc, ← mul_assoc (m.word l a b), ih ht,
      ← mul_assoc, (m.diag_comm_tail l a hi _ _).symm.eq, mul_assoc,
      m.target, (m.comm_tail l a a hi _).symm.eq]

theorem source_word (hl : l.Nodup) :
    star (m.word l a b) * m.word l a b = m.word l b b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hc : Commute (star (m.word l a b)) (m.E i (b i) (b i)) := by
      rw [commute_star_comm, m.diag_star]
      exact (m.comm_tail l a b hi _).symm
    simp only [cons,star_mul]
    rw [mul_assoc, ← mul_assoc (star (m.E i _ _)), m.source,
      ← mul_assoc, hc.eq, mul_assoc, ih ht]

theorem row_word (hl : l.Nodup) : m.word l a a * m.word l a b = m.word l a b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    simp only [cons]
    rw [mul_assoc, ← mul_assoc (m.word l a a), (m.diag_comm_tail l a hi _ _).eq,
      mul_assoc (m.E i (a i) (b i)), ih ht, ← mul_assoc, m.left]

theorem col_word (hl : l.Nodup) : m.word l a b * m.word l b b = m.word l a b := by
  rw [← m.source_word l a b hl, ← mul_assoc, m.target_word l a b hl, m.row_word l a b hl]

theorem word_star (hl : l.Nodup) : star (m.word l a a) = m.word l a a := by
  have h := congrArg star (m.target_word l a a hl)
  rw [star_mul,star_star,m.target_word l a a hl] at h
  exact h.symm

theorem selects {i : ι} (hi : i ∈ l) :
    m.E i (a i) (a i) * m.word l a b = m.word l a b := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases he : i = j
    · subst j
      rw [cons,← mul_assoc,m.left]
    · rw [cons,← mul_assoc,(m.commute _ _ he _ _ _).eq,mul_assoc,ih ((List.mem_cons.mp hi).resolve_left he)]

theorem orth_word (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hne : a ≠ b) :
    m.word l a a * m.word l b b = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hs := congrArg star (m.selects l a a (hall i))
  rw [star_mul,m.word_star _ _ hl,m.diag_star] at hs
  calc
    _ = m.word l a a * m.E i (a i) (a i) * (m.E i (b i) (b i) * m.word l b b) := by
      rw [hs,m.selects _ _ _ (hall i)]
    _ = 0 := by
      rw [mul_assoc,← mul_assoc (m.E i _ _),m.orth _ _ _ hi,zero_mul,mul_zero]

/-- Testing all lists of diagonal outcomes is faithful. This proof eliminates
one register at a time, keeping the order of the others. -/
theorem test_word [DecidableEq ι] (hl : l.Nodup) (default : ∀ i, S i) {X Y : Op}
    (h : ∀ u, X * m.word l u u = Y * m.word l u u) : X = Y := by
  induction l with
  | nil => simpa using h default
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    apply ih ht
    intro u
    have each (v : S i) :
        X * (m.E i v v * m.word l u u) = Y * (m.E i v v * m.word l u u) := by
      let w := Function.update u i v
      have hh : m.word l w w = m.word l u u := by
        unfold word
        congr 1
        refine List.map_congr_left fun j hj ↦ ?_
        simp only [w, Function.update_of_ne (show j ≠ i from fun he ↦ hi (he ▸ hj))]
      have he := h w
      rw [cons,hh,show w i = v from Function.update_self ..] at he
      exact he
    have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (S i))) rfl (fun v _ ↦ each v)
    rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,m.total,one_mul] at hh
    exact hh

theorem total_word [Fintype ι] [DecidableEq ι] (hl : l.Nodup)
    (hall : ∀ i, i ∈ l) (default : ∀ i, S i) : ∑ u, m.word l u u = 1 := by
  classical
  apply m.test_word l hl default
  intro u
  rw [Finset.sum_mul,Finset.sum_eq_single u,m.row_word _ _ _ hl,one_mul]
  · exact fun v _ hv ↦ m.orth_word l v u hl hall hv
  · simp

end Frame
end Onsiteability
