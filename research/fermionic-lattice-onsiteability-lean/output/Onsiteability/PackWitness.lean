import Onsiteability.PackNetwork
import Onsiteability.ScalarModes

/-!
# Returning an intermediate scalar model to the one-device format

A change of boson coordinates fixes each original physical operator. It
transports the entire readout, all local representations and all input
equalities before we construct the final circuit.
-/

noncomputable section
namespace Onsiteability

theorem window_mono {r t : ℕ} (h : r ≤ t) (L : ℕ) (x : Site) :
    window L r x ⊆ window L t x := Finset.image_mono (fun z ↦ wrap L (x+z)) (box_mono h)

def Readout.enlarge {L I : Type} [Fintype I] {n : Site → Region} {N d m r t : ℕ}
    (p : Readout L I n N d m r) (h : r ≤ t) : Readout L I n N d m t where
  toResolution := p.toResolution
  label := p.label
  periodic := p.periodic
  test z i j he := by
    obtain ⟨Z,hz,ht⟩ := p.test z i j he
    exact ⟨Z,localAlg_mono (Finset.sup_mono (window_mono h _ _)) hz,ht⟩

namespace Pack
variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {F : Family G} {q : L → B}
  {a : B → Density.Rule L Angle}

def turn (w : U) (v : Site → G →* U) (x : Site) : G →* U :=
  (MulAut.conj w).toMonoidHom.comp (v x)

theorem turn_product {N : ℕ} (b : Blocking N) (m d : ℕ) (w : U)
    (v : Site → G →* U) (g : G) :
    (packed b m d).product (turn w v) g = act w (b.product v g) := by
  change _ = (MulAut.conj w) ((b.anchor.toList.map fun i ↦ v i g).prod)
  rw [map_list_prod,List.map_map]
  rfl

theorem return_to_device {d m r n t : ℕ} {b : Blocking (d*n)}
    (ht : 1 < t) (hb : b.Bounded r)
    (hF : ∀ g, LocalEven ((torus (d*n)).sup F.cell.net) (F.op (d*n) g))
    {v u : Site → G →* U}
    (hr : ∀ i ∈ b.anchor, Onsite e (rawAux b m t i) (v i) ∧ Reference e (rawAux b m t i) (v i) ∧
      Onsite e (rawBlock b m t F.cell i) (u i))
    {p : Readout L I (rawNet b m t F.cell) (d*n) d n r} {f : Texture.Square n → Address}
    (hm : Texture.Modes s q p (b.product u) f)
    (ha : Texture.Monomial e p (fun g ↦ F.op (d*n) g * b.product v g) (b.product u) a) :
    Texture.ScalarModesAt s F q a d n (max r (r * 2^m * t)) := by
  obtain ⟨w,hw,hfix,haux,hblock,hnet⟩ := global b m t F.cell ht
  have he (g : G) : F.op (d*n) g * (packed b m t).product (turn w v) g =
      act w (F.op (d*n) g * b.product v g) := by
    have h : act w (F.op (d*n) g) = F.op (d*n) g := Subtype.ext (hfix _ _ (hF g).1)
    rw [turn_product,act_mul,h]
  have hm' := hm.recode hw hnet (raw_modes b m t F.cell) (turn_product b m t w u)
  have ha' := ha.recode hw hnet he (turn_product b m t w u)
  have hrt : r ≤ max r (r * 2^m * t) := le_max_left _ _
  refine ⟨packed b m t,turn w v,turn w u,packed_bounded b m t hb (by omega),
    fun i hi ↦ ?_,I,inferInstance,(p.recode hw hnet).enlarge hrt,f,?_,ha'⟩
  · obtain ⟨hv,hp,hu⟩ := hr i hi
    exact ⟨hw.onsite (haux i hi).1 (raw_aux_modes b m t i) hv,
      hw.reference (haux i hi).1 (haux i hi).2 (raw_aux_modes b m t i) hp,
      hw.onsite (hblock i hi) (raw_block_modes b m t F.cell i) hu⟩
  · refine ⟨hm'.1,fun x ↦ ?_,hm'.2.2⟩
    have hs := Finset.sup_mono (f := (packed b m t).net F.cell)
      (window_mono hrt (d*n) (shift d (Texture.rep x)))
    exact hs.1 (hm'.2.1 x)

end Pack
end Onsiteability
