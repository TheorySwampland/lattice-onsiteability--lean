import Onsiteability.SquareFrame

/-! # A literal rectangular index window shared by disks and square faces -/

noncomputable section
namespace Onsiteability.Tangent
open Real

def boundary (n r : ℕ) (c : Cell) (p : 0 < n) : CircleNet where
  n := c.net
  separated := c.separated
  active := frame n r
  coord := coord n
  period := (disk n).circumference
  pos := by
    change 0 < 2*π*n
    positivity

def window (r k : ℕ) (a b : ℤ) : Finset Site :=
  (box (11*k)).filter (fun x ↦ (-(r:ℤ) ≤ x.2 ∧ x.2 < 0) ∧ a < -x.1 ∧ -x.1 ≤ b)

def Flat (s : CircleNet) (c : Cell) (n r k : ℕ) :=
  ∀ a b : ℤ, -(3*(k:ℤ)) ≤ a → b ≤ 3*(k:ℤ) →
    s.arc (between n a) (between n b) = (window r k a b).sup c.net

variable {n k r : ℕ}

theorem flat_of_columns (s : CircleNet) (c : Cell) (p : 1 ≤ k) (h : threshold k ≤ n)
    (sn : s.n = c.net) (sc : s.coord = coord n) (sp : s.period = (disk n).circumference)
    (near : ∀ y ∈ s.active, ∀ i, |offset n y i| ≤ 4*(k:ℝ) → y ∈ box (11*k))
    (active : ∀ x ∈ box (12*k), x ∈ s.active ↔ -(r:ℤ) ≤ x.2 ∧ x.2 < 0) :
    Flat s c n r k := by
  intro a b l z
  have e : s.slice (between n a) (between n b) = window r k a b := by
    ext x
    rw [columns p h sc sp near l z,window,Finset.mem_filter]
    by_cases hx : x ∈ box (11*k)
    · rw [active x (box_mono (by omega) hx)]
      tauto
    · simp [hx]
  rw [CircleNet.arc,e,sn]

theorem disk_flat (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (c : Cell) (hd : (disk n).Large r) :
    Flat ((plainCut (disk n)).circle c hd) c n r k :=
  flat_of_columns _ _ p h ((disk n).plain_net r c) rfl rfl
    (fun _ hx _ ↦ disk_near p h hr (Finset.mem_inter.mp hx).2)
    (fun _ ↦ disk_belt p h hr)

theorem square_flat (p : 1 ≤ k) (h : threshold k ≤ n) (hr : r ≤ k)
    (c : Cell) (pn : 0 < n) : Flat (boundary n r c pn) c n r k :=
  flat_of_columns _ _ p h rfl rfl rfl
    (fun _ hx _ ↦ frame_near p h hr hx) (fun _ ↦ frame_window p h hr)

def ratio (c : Cell) (r k : ℕ) (u : U) : ℚ :=
  Cut.ratio u ((window r k (-2*k) 0).sup c.net) ((window r k (-k:ℤ) k).sup c.net)
    ((window r k (-3*k) (-k:ℤ)).sup c.net) ((window r k (-k:ℤ) 0).sup c.net)

theorem Flat.flow {s : CircleNet} {c : Cell} (h : Flat s c n r k) (u : U) :
    s.flow u k (between n 0) = ratio c r k u := by
  have L := h (-2*k) 0 (by omega) (by omega)
  have I := h (-(k:ℤ)) k (by omega) (by omega)
  have O := h (-3*k) (-(k:ℤ)) (by omega) (by omega)
  have V := h (-(k:ℤ)) 0 (by omega) (by omega)
  have e (a : ℤ) : between n a = between n 0 + a := by unfold between; push_cast; ring
  rw [e (-2*k)] at L
  rw [e (-(k:ℤ)),e (k:ℤ)] at I
  rw [e (-3*k),e (-(k:ℤ))] at O
  rw [e (-(k:ℤ))] at V
  push_cast at L I O V
  unfold CircleNet.flow CircleNet.left CircleNet.band CircleNet.outsideL CircleNet.halfL
  simp only [sub_eq_add_neg,neg_mul] at L I O V ⊢
  rw [L,I,O,V]
  rfl

end Onsiteability.Tangent
