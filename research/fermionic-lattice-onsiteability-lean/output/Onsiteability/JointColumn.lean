import Onsiteability.BlockReadout
import Onsiteability.LetterMap

/-!
# Column identities after adjoining an honest factor

The fresh representation appears on both sides of the same scalar
equality. Its individual mode law survives multiplication by the old
onsite target, even when the old input is not supported on one block.
-/

noncomputable section
namespace Onsiteability.Pack
open Density Density.Texture SignWord Texture

theorem multiply_input {A V W : U} {P Q : Op} {z : Angle}
    (ht : Commute W.val P) (h : A.val * P = scalar z * (V.val * P)) :
    (A*W).val * (P*Q) = scalar z * ((V*W).val * (P*Q)) := by
  change A.val * W.val * (P*Q) = scalar z * (V.val * W.val * (P*Q))
  rw [op_interchange ht,op_interchange ht,h,mul_assoc]

theorem multiply_target {V W : U} {P Q X Y : Op}
    (ht : Commute W.val P) (hy : Commute Y (V.val * P))
    (h : X * (V.val * P) = V.val * P) (k : Y * (W.val * Q) = W.val * Q) :
    X * Y * ((V*W).val * (P*Q)) = (V*W).val * (P*Q) := by
  change X * Y * (V.val * W.val * (P*Q)) = _
  rw [op_interchange ht,op_interchange hy,h,k]
  exact (op_interchange ht V.val Q).symm

theorem multiply_mode {V W c : U} {P Q : Op} {t : F₂}
    (hw : Commute W.val P) (hc : Commute c.val P) (hv : Commute V.val c.val)
    (h : Rotates Q W c t) : Rotates (P*Q) (V*W) c t := by
  have he : W.val * c.val * Q = scalar (sign t) * (c.val * W.val) * Q := h.2
  refine ⟨hc.mul_right h.1,?_⟩
  change V.val * W.val * c.val * (P*Q) =
    scalar (sign t) * (c.val * (V.val * W.val)) * (P*Q)
  rw [mul_assoc V.val W.val,op_interchange (hw.mul_left hc),he,
    mul_assoc (scalar (sign t)),← mul_assoc (V.val * P),(scalar_comm _ _).symm.eq,
    mul_assoc (scalar _),← op_interchange (hc.mul_left hw) V.val Q,
    ← mul_assoc V.val c.val,hv.eq,mul_assoc c.val,← mul_assoc (scalar _)]

variable {B G I J L : Type} [Group G] [Group B] [Fintype I] [Fintype J]
  {e : Extension G B} {s : Section e} {d n r : ℕ} {c : Cell} {b : Blocking (d*n)}
  {W : G →* U} (p : Readout L I (b.net c) (d*n) d n r)
  {q : Resolution (b.anchor.sup (labelNet (Nat.card B))) J}
  {read : J → Site → B} (h : ExtraAction s b (box r).card W q read)
  {α : Square n → Site} (ha : ∀ v, α v ∈ b.anchor)
  (hw : ∀ z, α (reduce n z) ∈ window (d*n) r (shift d z))
  {V : G → U}
  (hv : ∀ g, LocalEven ((torus (d*n)).sup (b.net c)) (V g))
  (hW : Onsite e (b.anchor.sup (extra b (box r).card (Nat.card B))) W)

include hv hW

theorem with_modes [NeZero n] {f : Square n → Address}
    (h₁ : Function.Injective f)
    (h₂ : ∀ i, f i ∈ (extra b (box r).card (Nat.card B) (α i)).1) :
    Modes s (fun x : L × B ↦ x.2) (withLabel p h ha hw) (fun g ↦ V g * W g) f := by
  refine ⟨h₁,placed _ c ha hw h₂,fun g j v ↦ ?_⟩
  have hd := separate b (box r).card (Nat.card B) c (torus (d*n)) b.anchor
  have hm := majorana_mem (x := f v) (R := b.anchor.sup (extra b (box r).card (Nat.card B)))
    ((show extra b (box r).card (Nat.card B) (α v) ≤ _ from
      Finset.le_sup (f := extra b (box r).card (Nat.card B)) (ha v)).1 (h₂ v))
  have hc := commute_external (Prod.disjoint_iff.mp hd) (p.mem j.1) (p.even _) hm
  have hu := commute_external (Prod.disjoint_iff.mp hd) (hv (lift s g)).1 (hv _).2 hm
  have h₃ := commute_external (Prod.disjoint_iff.mp hd.symm)
    (hW.1 (lift s g)).1 (hW.1 _).2 (p.mem j.1)
  change Rotates (p.P j.1 * q.P j.2) _ _
    (coeff (omega s) g (read j.2 (α (reduce n (rep v)))))
  rw [reduce_rep]
  exact multiply_mode h₃ hc.symm hu (h.2.2 g j.2 _ (ha v) (f v) (h₂ v))

theorem with_monomial [MulAction B L] {A : G → U} {a : B → Density.Rule L Angle}
    (ht : Monomial e p A V a) :
    Monomial e (withLabel p h ha hw) (fun g ↦ A g * W g) (fun g ↦ V g * W g)
      (fun g ↦ letters Prod.fst (a g)) := by
  intro g
  obtain ⟨z,hz⟩ := ht g
  refine ⟨z,fun j ↦ ?_⟩
  obtain ⟨i,hi,hu,hx⟩ := hz j.1
  obtain ⟨k,hk,hy⟩ := h.2.1 g j.2
  have hd := separate b (box r).card (Nat.card B) c (torus (d*n)) b.anchor
  have hwp := commute_external (Prod.disjoint_iff.mp hd.symm) (hW.1 g).1 (hW.1 g).2 (p.mem j.1)
  have hy' := commute_external (Prod.disjoint_iff.mp (aux_disjoint b c _).symm)
    (q.mem k) (q.even k) (mul_mem (hv g).1 (p.mem j.1))
  refine ⟨(i,k),?_,multiply_target hwp hy' hu hy,?_⟩
  · funext z
    exact Prod.ext (congrFun hi z) (hk _ (ha _))
  · rw [letters_total]
    exact multiply_input hwp hx

end Onsiteability.Pack
