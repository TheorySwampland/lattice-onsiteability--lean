import Onsiteability.Padding

/-!
# Products of interval calculations on disjoint systems

Each of the two component expressions is an even operator on a specified
region. The ambient expression is their ordered product. The rule for Δ
is proved for the supplied left half, so it also applies to the total
interval by instantiation with that interval.
-/

noncomputable section
namespace Onsiteability

def SeparatedProduct (R S : Region) (a u v : U) : Prop :=
  LocalEven R u ∧ LocalEven S v ∧ a = u * v

namespace SeparatedProduct
variable {R S : Region} (hd : Disjoint R S)
  {a b u v w t : U}

theorem pair (hu : LocalEven R u) (hv : LocalEven S v) : SeparatedProduct R S (u*v) u v :=
  ⟨hu,hv,rfl⟩

include hd

theorem mul (ha : SeparatedProduct R S a u v) (hb : SeparatedProduct R S b w t) :
    SeparatedProduct R S (a*b) (u*w) (v*t) :=
  ⟨ha.1.mul hb.1,ha.2.1.mul hb.2.1,by
    rw [ha.2.2,hb.2.2,interchange (ha.2.1.commute hb.1 (Prod.disjoint_iff.mp hd.symm))]⟩

theorem inv (ha : SeparatedProduct R S a u v) :
    SeparatedProduct R S a⁻¹ u⁻¹ v⁻¹ :=
  ⟨ha.1.inv,ha.2.1.inv,by
    rw [ha.2.2,mul_inv_rev,(ha.2.1.inv.commute ha.1.inv (Prod.disjoint_iff.mp hd.symm)).eq]⟩

theorem rotate (ha : SeparatedProduct R S a u v) (hb : SeparatedProduct R S b w t) :
    SeparatedProduct R S (act a b) (act u w) (act v t) :=
  (ha.mul hd hb).mul hd (ha.inv hd)

variable {B : Type} [Group B] {D D₁ D₂ : B → U} {O O₁ O₂ L L₁ L₂ : B → B → U}
  {Γ Γ₁ Γ₂ : B → B → B → U}
  (d : ∀ g, SeparatedProduct R S (D g) (D₁ g) (D₂ g))
  (o : ∀ g h, SeparatedProduct R S (O g h) (O₁ g h) (O₂ g h))
  (p : ∀ g h, SeparatedProduct R S (L g h) (L₁ g h) (L₂ g h))
  (q : ∀ g h k, SeparatedProduct R S (Γ g h k) (Γ₁ g h k) (Γ₂ g h k))

include d o

theorem associator (g h k : B) :
    SeparatedProduct R S (gamma D O g h k) (gamma D₁ O₁ g h k) (gamma D₂ O₂ g h k) :=
  ((o g h).mul hd (o (g*h) k)).mul hd
    ((((d g).rotate hd (o h k)).mul hd (o g (h*k))).inv hd)

include p in
theorem discrepancy (g h k l : B) :
    SeparatedProduct R S (delta D O L g h k l) (delta D₁ O₁ L₁ g h k l)
      (delta D₂ O₂ L₂ g h k l) :=
  (((o g h).mul hd (d (g*h))).rotate hd (p k l)).mul hd
    ((((d g).mul hd (d h)).rotate hd (p k l)).inv hd)

include q in
theorem top (g h k l : B) :
    SeparatedProduct R S (numerator D O Γ g h k l) (numerator D₁ O₁ Γ₁ g h k l)
      (numerator D₂ O₂ Γ₂ g h k l) :=
  ((q g h k).mul hd (((d g).rotate hd (o h k)).rotate hd (q g (h*k) l))).mul hd
    ((d g).rotate hd (q h k l))

include p q

theorem bottom (g h k l : B) :
    SeparatedProduct R S (denominator D O L Γ g h k l) (denominator D₁ O₁ L₁ Γ₁ g h k l)
      (denominator D₂ O₂ L₂ Γ₂ g h k l) :=
  (((o g h).rotate hd (q (g*h) k l)).mul hd (discrepancy hd d o p g h k l)).mul hd
    ((((d g).mul hd (d h)).rotate hd (o k l)).rotate hd (q g h (k*l)))

theorem four (g h k l : B) :
    nu D O L Γ g h k l = nu D₁ O₁ L₁ Γ₁ g h k l * nu D₂ O₂ L₂ Γ₂ g h k l :=
  ((top hd d o q g h k l).mul hd ((bottom hd d o p q g h k l).inv hd)).2.2

end SeparatedProduct
end Onsiteability
