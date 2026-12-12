import Onsiteability.ScalarBlocking

/-! # Oriented sum of the two scalar edge functions on a half disk -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L] {d : ℕ}

def rightHalf (v : Point) : Bool := decide (0 < v.1)
def cells (n : ℕ) := (box n).filter (fun v ↦ round n v)
def line (l : ℤ) (i : ℕ) : Point := (0,l+i)
def pole (l : ℤ) : Point := (1,l)
def Spans (M : Finset Point) (l : ℤ) (n : ℕ) :=
  M.filter (fun v ↦ v.1 = 0) = (Finset.range n).image (line l)

theorem cells_span (n : ℕ) : Spans (cells n) (-(n:ℤ)) (2*n+1) := by
  ext x
  obtain ⟨a,b⟩ := x
  simp only [cells,Finset.mem_filter,Finset.mem_image,Finset.mem_range,line,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m,_⟩,rfl⟩
    rw [mem_box] at m
    dsimp only at m
    exact ⟨(b+n).toNat,by omega,rfl,by omega⟩
  rintro ⟨i,hi,rfl,rfl⟩
  refine ⟨⟨by rw [mem_box]; dsimp; omega,?_⟩,rfl⟩
  rw [round_column n,decide_eq_true_eq]
  omega

def flux (M : Finset Point) (I : Mask) : ((Point → A) × (Point → A)) →+ A where
  toFun a := ∑ v ∈ M, boundary (clip I a.1) (clip I a.2) v
  map_zero' := by simp [boundary,diff,clip,keep]
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [boundary,diff,clip,Prod.fst_add,Prod.snd_add,Pi.add_apply,keep_add]
    abel

theorem one_cell (f : Point → A) (i : Point) :
    boundary (clip rightHalf (diff ey f)) (clip rightHalf (-diff ex f)) i =
      if i.1 = 0 then f (1,i.2) - f (1,i.2+1) else 0 := by
  have p : rightHalf (i+ey) = rightHalf i := by simp [rightHalf,ey]
  have q : rightHalf (i+ex) = decide (0 < i.1+1) := by simp [rightHalf,ex]
  simp only [boundary,diff,clip,p,q,Pi.neg_apply,add_right_comm i ey ex]
  rw [rightHalf]
  by_cases h : 0 < i.1
  · simp only [decide_eq_true h,decide_eq_true (by omega : 0 < i.1+1),keep,ite_true,
      ite_eq_right (ne_of_gt h)]
    abel
  by_cases y : i.1 = 0
  · obtain ⟨x,z⟩ := i
    change x = 0 at y
    subst x
    simp [keep,ex,ey]
  simp [h,y,keep,show ¬0 < i.1+1 by omega]

theorem flux_curl {M : Finset Point} {l : ℤ} {n : ℕ} (h : Spans M l n) (f : Point → A) :
    flux M rightHalf (diff ey f,-diff ex f) = f (pole l) - f (pole (l+n)) := by
  change (∑ v ∈ M, boundary (clip rightHalf (diff ey f)) (clip rightHalf (-diff ex f)) v) = _
  simp only [one_cell,← Finset.sum_filter]
  rw [h,Finset.sum_image (fun i _ j _ e ↦ by
    have := congrArg Prod.snd e
    simp only [line] at this
    omega)]
  let g := fun i : ℕ ↦ f (pole (l+i))
  simpa only [g,line,pole,Nat.cast_zero,add_zero,Nat.cast_succ,add_assoc]
    using Finset.sum_range_sub' g n

end Onsiteability.Plaquette
