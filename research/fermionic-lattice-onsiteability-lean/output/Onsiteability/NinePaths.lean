import Onsiteability.Rephasing

/-!
# Nine paths across the five-object associahedron

The variables name the 21 directed edges between the 14 bracketings
numbered in the companion proof. The six pentagons carry central
phases. The remaining three faces are ordinary commuting squares.
-/

namespace Onsiteability.Pentagon

variable {A C : Type} [Group A] [CommGroup C] {ι : C →* A}

theorem nine_paths (hc : ScalarMap ι) (hi : Function.Injective ι)
    {a12 a13 a16 a24 a27 a35 a38 a45 a410 a511 a67 a69 a712 a89 a813 a914
      a1011 a1012 a1113 a1214 a1314 : A} {p q r s t u : C}
    (h1 : a1214*a712*a67 = ι p * (a914*a69))
    (h2 : a67*a16 = a27*a12)
    (h3 : a1012*a410*a24 = ι q * (a712*a27))
    (h4 : a1314*a1113*a1011 = ι r * (a1214*a1012))
    (h5 : a1011*a410 = a511*a45)
    (h6 : a45*a24*a12 = ι s * (a35*a13))
    (h7 : a1113*a511*a35 = ι t * (a813*a38))
    (h8 : a914*a89 = a1314*a813)
    (h9 : a89*a38*a13 = ι u * (a69*a16)) : s*t*u = p*q*r := by
  have left : a1314*a1113*a1011*a410*a24*a12 = ι (r*q*p) * (a914*a69*a16) := by
    calc
      _ = ι r * (a1214 * (a1012*a410*a24) * a12) := by rw [h4]; simp only [mul_assoc]
      _ = ι (r*q) * (a1214*a712*(a27*a12)) := by
        rw [h3,← mul_assoc a1214 (ι q),(hc q a1214).symm.eq,map_mul]
        simp only [mul_assoc]
      _ = _ := by
        rw [← h2,← mul_assoc (a1214*a712),h1,map_mul (f := ι) (r*q)]
        simp only [mul_assoc]
  have right : a1314*a1113*a1011*a410*a24*a12 = ι (s*t*u) * (a914*a69*a16) := by
    calc
      _ = a1314*a1113*a511*(a45*a24*a12) := by
        rw [mul_assoc (a1314*a1113) a1011 a410,h5]
        simp only [mul_assoc]
      _ = ι s * (a1314 * (a1113*a511*a35) * a13) := by
        rw [h6,← mul_assoc _ (ι s),(hc s _).symm.eq]
        simp only [mul_assoc]
      _ = ι (s*t) * (a914 * (a89*a38*a13)) := by
        rw [h7,← mul_assoc a1314 (ι t),(hc t a1314).symm.eq,map_mul]
        rw [← mul_assoc a914,← mul_assoc a914,h8]
        simp only [mul_assoc]
      _ = _ := by
        rw [h9,← mul_assoc a914 (ι u),(hc u a914).symm.eq,map_mul (f := ι) (s*t)]
        simp only [mul_assoc]
  have k := hi (mul_right_cancel (right.symm.trans left))
  exact k.trans (by ac_rfl)

end Onsiteability.Pentagon
