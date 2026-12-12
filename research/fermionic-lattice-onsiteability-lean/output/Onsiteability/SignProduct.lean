import Onsiteability.SignWord

/-!
# The multiplication table of corrected words

The operator is computed by a finite product. Its formula is independent
of the enumeration of the gates. A change of order only changes which
local crossing signs occur in that product.
-/

noncomputable section
namespace Onsiteability.SignWord
open Density.Texture
variable {ι : Type} [DecidableEq ι] (K : Form ι) (u : ι → U)

/-- A word in an arbitrary prescribed order. -/
def ordered (l : List ι) (a : ι → F₂) : Signed K :=
  (l.map fun i ↦ letter K u i (a i)).prod

@[simp] theorem ordered_nil (a : ι → F₂) : ordered K u [] a = 1 := rfl

theorem ordered_cons (i : ι) (l : List ι) (a : ι → F₂) :
    ordered K u (i::l) a = letter K u i (a i) * ordered K u l a := rfl

theorem ordered_bits (l : List ι) (a : ι → F₂) :
    (ordered K u l a).bits = (l.map fun i ↦ Pi.single i (a i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [ordered_cons,Signed.bits_mul,ih,List.map_cons,List.sum_cons]
    rfl

theorem ordered_zero {l : List ι} {a : ι → F₂} (h : ∀ i ∈ l, a i = 0) :
    ordered K u l a = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [ordered_cons,h _ (List.mem_cons_self ..),letter_zero,one_mul]
    exact ih fun j hj ↦ h _ (List.mem_cons_of_mem i hj)

/-- The phase inserted at an individual location depends only on the
row of K and the as yet unwritten part of the field. -/
theorem step_op (i : ι) (l : List ι) (a : ι → F₂) :
    (ordered K u (i::l) a).op =
      sg (K (Pi.single i (a i)) (ordered K u l a).bits) *
        (parityPower (u i) (Multiplicative.ofAdd (a i)) * (ordered K u l a).op) := rfl

variable {K u}

theorem Relations.perm (h : Relations K u) {l l' : List ι} (hp : l.Perm l') (a : ι → F₂) :
    ordered K u l a = ordered K u l' a :=
  (hp.map _).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall
    (fun _ _ ↦ h.commute _ _ _ _)))

theorem Relations.ordered_add (h : Relations K u) (l : List ι) (a b : ι → F₂) :
    ordered K u l (a+b) = ordered K u l a * ordered K u l b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (letter K u i (b i)) (ordered K u l a) := by
      apply Commute.list_prod_right
      intro y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact h.commute _ _ _ _
    rw [ordered_cons,ordered_cons,ordered_cons,Pi.add_apply,h.letter_add,ih,
      mul_assoc,← mul_assoc (letter K u i (b i)),hc.eq,mul_assoc (ordered K u l a),mul_assoc]

variable [Fintype ι]

def product (K : Form ι) (u : ι → U) (a : ι → F₂) : U :=
  (ordered K u Finset.univ.toList a).op

theorem full_bits (K : Form ι) (u : ι → U) (a : ι → F₂) :
    (ordered K u Finset.univ.toList a).bits = a := by
  rw [ordered_bits,Finset.sum_map_toList]
  funext i
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single i a

theorem product_zero (K : Form ι) (u : ι → U) : product K u 0 = 1 := by
  rw [product,ordered_zero K u (a := 0) (fun _ _ ↦ rfl),Signed.op_one]

theorem Relations.single (h : Relations K u) (i : ι) :
    product K u (atom i) = u i := by
  let l := (Finset.univ : Finset ι).toList
  have hi : i ∈ l := by simp [l]
  have he : ordered K u (l.erase i) (atom i) = 1 := by
    apply ordered_zero
    intro j hj
    have hn : j ≠ i := by
      intro e
      subst j
      exact (List.nodup_cons.mp ((List.perm_cons_erase hi).nodup_iff.mp
        (Finset.nodup_toList _))).1 hj
    simp [atom,hn]
  change (ordered K u l _).op = _
  rw [h.perm (List.perm_cons_erase hi),ordered_cons,he,mul_one,
    show atom i i = 1 from Pi.single_eq_same _ _,letter_one]

/-- Exact multiplication law on an arbitrary finite set of gates. -/
theorem Relations.product_mul (h : Relations K u) (a b : ι → F₂) :
    product K u a * product K u b = sg (K a b) * product K u (a+b) := by
  unfold product
  rw [h.ordered_add,Signed.op_mul,full_bits,full_bits,← mul_assoc,sg_sq,one_mul]

end Onsiteability.SignWord
