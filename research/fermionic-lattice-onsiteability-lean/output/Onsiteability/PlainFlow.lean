import Onsiteability.PlainReference
import Onsiteability.PhysicalTable
import Onsiteability.PackedDisk

/-! # Carry the actual unpadded reference defect through the comparison and back -/

noncomputable section
namespace Onsiteability
open CommonDevice

theorem CircleNet.Range.widen {s : CircleNet} {u : U} {v w : ℝ} (h : s.Range u v)
    (hw : v ≤ w) : s.Range u w :=
  ⟨h.preserves,fun a b ab X hx ↦ localAlg_mono (s.mono (by linarith) (by linarith))
    (h.forward a b ab X hx),fun a b ab X hx ↦ localAlg_mono
    (s.mono (by linarith) (by linarith)) (h.backward a b ab X hx)⟩

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {D : Disk} {r m R : ℕ} {a : Restriction B}

theorem Disk.plain_retain (D : Disk) (r : ℕ) : (plainCut D).retain D r = plainCut D := by
  unfold Cut.retain plainCut
  congr 1
  funext i
  split <;> rfl

theorem Restriction.plain_range (ha : a.Agrees D r f s) (ec : a.cut = plainCut D) (g k : B) :
    Bidirectional f.cell.net (D.sites 0) (3*(r*r)) (a.omegaBoundary D r f s g k) := by
  have h := ha.defect_range g k
  rw [ec,D.plain_net] at h
  exact h

theorem Restriction.pack_plain [Finite B] (he : Central e) (hf : Admissible e f)
    (ha : a.Agrees D m f s) (ec : a.cut = plainCut D) (hm : m ≤ r)
    (hr : outerBound r (Nat.card B) ≤ R) :
    ∃ b : Restriction B, b.cut = outerCut D r (Nat.card B) ∧ b.Agrees D R f s ∧
      b.omegaBoundary D R f s = a.omegaBoundary D m f s := by
  obtain ⟨p⟩ := Packing.exists_packing he (D.plain_valid r) hr f.cell
  let b := a.retained D m a.boundary
  have h : b.Agrees D R f s := ha.retained (hm.trans p.le)
  have eq : b.cut = (plainCut D).retain D r := by
    change a.cut.retain D m = _
    rw [ec,D.plain_retain,D.plain_retain]
  refine ⟨p.pack s b,rfl,p.agrees eq h hf,?_⟩
  funext g k
  have o : b.omegaBoundary D R f s g k = a.omegaBoundary D m f s g k :=
    retained_omega (hm.trans p.le) g k
  rw [p.omega eq h,o]
  exact Subtype.ext (p.physical _ _ (plain_range ha ec g k).localEven.1)

theorem Disk.physical_flow {z : Cut} {c : Cell} {u : U}
    (hd : D.Large R) (hr : m+16*(m*m) ≤ R) (sub : (plainCut D).inside ⊆ z.inside)
    (v : Bidirectional c.net (D.sites 0) (3*(m*m)) u)
    (l : LocalEven (z.circle c hd).whole u)
    (k : (z.circle c hd).Range u (6*(buffer R/10))) :
    let p := (plainCut D).circle c hd
    let w := buffer R/10
    LocalEven p.whole u ∧ p.Range u w ∧
      ∀ t, (z.circle c hd).flow u (6*w) t = p.flow u w t := by
  let p := (plainCut D).circle c hd
  let t := z.circle c hd
  let w := buffer R/10
  have small := Disk.plain_local (r := R) (c := c) sub l v.localEven
  have h : p.Range u w := Cut.comparison_range hd hr small (by rw [D.plain_net]; exact v)
  have pos : 0 ≤ w := div_nonneg (buffer_pos R).le (by norm_num)
  have large : 16*(6*w) ≤ D.circumference := by unfold w; linarith [hd.long,buffer_pos R]
  have e : p.active ⊆ t.active := Finset.inter_subset_inter sub (Finset.Subset.refl _)
  have i (x : Site) : p.n x ≤ t.n x := by
    change (plainCut D).net D R c x ≤ z.net D R c x
    rw [D.plain_net]
    exact le_sup_left
  refine ⟨small,h,fun x ↦ ?_⟩
  have g := (h.widen (by linarith : w ≤ 6*w)).subnet k small
    (by linarith) large large e i (fun _ _ ↦ rfl) x
  exact g.trans (h.scale pos (by linarith) (by change _ ≤ D.circumference; linarith) x)

end Onsiteability
