import Onsiteability.PackedRegisters

/-! # An input phase difference measurable on the complement fixes the entire core -/

noncomputable section
namespace Onsiteability.Plaquette
open Density
open scoped Classical
variable {B I : Type} [Fintype B] [Fintype I] {R : Region} {X Y Z W : U}
  {T A S : Finset Site} {net : Site → Region} {p : ∀ i, Resolution (net i) B}
  {P : Resolution (T.sup net) (T → B)} {Q : Resolution (A.sup net) (A → B)}
  {F H : (T → B) → Angle}

def InputPhase (P : Resolution R I) (X Y : U) (f : I → Angle) : Prop :=
  ∀ i, X.val * P.P i = scalar (f i) * (Y.val * P.P i)

theorem InputPhase.split {f h : I → Angle} {P : Resolution R I}
    (a : InputPhase P X Y f) (b : ∀ i, Eigen Z (P.P i) (h i)) :
    X = Y * (Z * P.gate (fun i ↦ f i - h i)) := by
  apply Subtype.ext
  apply P.ext_right
  intro i
  have u : Eigen (Z * P.gate (fun i ↦ f i - h i)) (P.P i) (f i) := by
    have z := (b i).mul (show Eigen (P.gate (fun i ↦ f i - h i)) (P.P i) (f i - h i)
      from P.diag_right _ i)
    rwa [add_sub_cancel] at z
  let K := Z * P.gate (fun i ↦ f i - h i)
  change _ = Y.val * K.val * P.P i
  rw [mul_assoc,show K.val * P.P i = _ from u,← mul_assoc,(scalar_comm _ _).symm.eq,
    mul_assoc,a]

def Outer (S : Finset Site) (F H : (T → B) → Angle) :=
  ∀ x y, (∀ i : T, (i : Site) ∉ S → x i = y i) → F x - H x = F y - H y

theorem IsPattern.outer (h : IsPattern p P) (a : Outer S F H) :
    LocalEven ((T \ S).sup net) (P.gate (fun i ↦ F i - H i)) := by
  apply P.gate_on
  intro i j ne
  have t : ∃ x : T, (x : Site) ∉ S ∧ i x ≠ j x := by
    by_contra! e
    exact ne (a i j e)
  obtain ⟨x,hx,u⟩ := t
  obtain ⟨Z,m,y⟩ := h.distinguish i j x u
  exact ⟨Z,localAlg_mono (Finset.le_sup (Finset.mem_sdiff.mpr ⟨x.property,hx⟩)) m,y⟩

theorem IsPattern.compare (h : IsPattern p P) (sep : Separated net) (a : Outer S F H)
    (m : InputPhase P X Y F) (z : ∀ i, Eigen Z (P.P i) (H i)) (q : LocalEven (A.sup net) Z)
    (l : Cut.AgreesOn W Y (A.sup net)) (s : S ⊆ A) :
    Cut.AgreesOn (W*Z) X (S.sup net) := by
  rw [m.split z]
  intro K hK
  rw [conjugate_mul,conjugate_mul,conjugate_mul,
    (h.outer a).fixes (sep.on_sets Finset.sdiff_disjoint) hK,
    l _ (q.ad_mem (localAlg_mono (Finset.sup_mono s) hK))]

def restrict (a : A ⊆ T) (x : T → B) : A → B := fun i ↦ x ⟨i,a i.property⟩

theorem IsPattern.restricts (h : IsPattern p P) (g : IsPattern p Q) (a : A ⊆ T) (x : T → B) :
    Q.P (restrict a x) * P.P x = P.P x :=
  (g _ _).mpr fun i ↦ h.single x ⟨i,a i.property⟩

theorem IsPattern.eigen (h : IsPattern p P) (g : IsPattern p Q) (a : A ⊆ T)
    {x : T → B} {z : Angle} (t : Eigen Z (Q.P (restrict a x)) z) :
    Eigen Z (P.P x) z := by
  have y := congrArg (fun v ↦ v * P.P x) t
  simpa only [Eigen,mul_assoc,h.restricts g a x] using y

end Onsiteability.Plaquette
