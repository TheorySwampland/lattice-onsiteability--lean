import Onsiteability.SpinExchange

/-!
# Implement a finite change of site coordinates on a prescribed set of registers

An auxiliary implementer may also act on unused ambient factors. Its
action on the requested generators is exact. It is a tool for transporting
an operator, with no assertion on the depth of the change of coordinates.
-/

noncomputable section
namespace Onsiteability.Relabel
open scoped Classical

variable {A : Finset Site} {u v : U} {a b : Slot} {x y z : Site} {R : Region}

theorem Sends.after (h : Sends u a y z) (k : Sends v a x y) : Sends (u*v) a x z := by
  constructor
  · rw [conjugate_mul,k.1,h.1]
  intro i j
  rw [conjugate_mul,k.2 i j]
  exact h.2 i j

theorem Sends.fixed (h : LocalEven R u) (d : Disjoint R (atom a x)) : Sends u a x x :=
  ⟨h.fixes (Prod.disjoint_iff.mp d) (create_mem (by simp [atom])),
    fun _ _ ↦ h.fixes (Prod.disjoint_iff.mp d) (spin_mem (by simp [atom]) _ _)⟩

theorem apart (e : x ≠ y ∨ a ≠ b) : Disjoint (atom a x) (atom b y) := by
  simp [atom,Prod.disjoint_iff]
  grind

theorem swap (a : Slot) (x y : ↥A) (h : x ≠ y) :
    ∃ u, LocalEven (A.sup (atom a)) u ∧ ∀ i : ↥A, Sends u a i.val (Equiv.swap x y i).val := by
  obtain ⟨u,l,p,q⟩ := exchange_slot (x := x.val) (y := y.val) (fun e ↦ h (Subtype.ext e)) a
  refine ⟨u,l.mono (sup_le (Finset.le_sup x.property) (Finset.le_sup y.property)),fun i ↦ ?_⟩
  by_cases e : i = x
  · subst i
    rw [Equiv.swap_apply_left]
    exact p
  by_cases b : i = y
  · subst i
    rw [Equiv.swap_apply_right]
    exact q
  rw [Equiv.swap_apply_of_ne_of_ne e b]
  exact Sends.fixed l (disjoint_sup_left.mpr
    ⟨apart (Or.inl fun k ↦ e (Subtype.ext k.symm)),apart (Or.inl fun k ↦ b (Subtype.ext k.symm))⟩)

theorem permute (a : Slot) (σ : Equiv.Perm (↥A)) :
    ∃ u, LocalEven (A.sup (atom a)) u ∧ ∀ i : ↥A, Sends u a i.val (σ i).val := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,LocalEven.one _,fun _ ↦ ⟨conjugate_one _,fun _ _ ↦ conjugate_one _⟩⟩
  | swap_mul _ x y h ih =>
    obtain ⟨u,l,k⟩ := ih
    obtain ⟨v,m,j⟩ := swap a x y h
    exact ⟨v*u,m.mul l,fun i ↦ (j _).after (k i)⟩

def total (A : Finset Site) (K : Finset Slot) := K.sup fun a ↦ A.sup (atom a)

theorem per_slot (K : Finset Slot) (σ : Equiv.Perm (↥A)) :
    ∃ u, LocalEven (total A K) u ∧ ∀ a ∈ K, ∀ i : ↥A, Sends u a i.val (σ i).val := by
  induction K using Finset.induction_on with
  | empty => exact ⟨1,LocalEven.one _,by simp⟩
  | @insert a K ha ih =>
    obtain ⟨u,l,p⟩ := permute a σ
    obtain ⟨v,m,q⟩ := ih
    have d : Disjoint (A.sup (atom a)) (total A K) :=
      Finset.disjoint_sup_right.mpr fun b hb ↦ Finset.disjoint_sup_left.mpr fun _ _ ↦
        Finset.disjoint_sup_right.mpr fun _ _ ↦ apart (Or.inr fun e ↦ ha (e.symm ▸ hb))
    have eq : total A (insert a K) = A.sup (atom a) ⊔ total A K := Finset.sup_insert
    rw [eq]
    refine ⟨u*v,(l.mono le_sup_left).mul (m.mono le_sup_right),fun b hb i ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl|t
    · exact (p i).after (Sends.fixed m (d.symm.mono_right (Finset.le_sup i.property)))
    have y : A.sup (atom b) ≤ total A K := Finset.le_sup (f := fun c ↦ A.sup (atom c)) t
    exact (Sends.fixed l (d.mono_right ((Finset.le_sup (σ i).property).trans y))).after (q b t i)

end Onsiteability.Relabel
