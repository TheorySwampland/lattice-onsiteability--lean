import Onsiteability.PentagonClosed

/-!
# Endpoint redefinitions and the two ends of a pentagon path

The total interval operator changes from O to P Q O. For now P
is the left change. The opposite change Q is removed from left
conjugations only with a proved commutation. Products are ordered.
-/

namespace Onsiteability.Pentagon

variable {A B : Type} [Group A] [Group B]

def adjusted (O P : B → B → A) (g h : B) := P g h * O g h

/-- Equation (15) for unchanged disk lifts. -/
def redefine (D : B → A) (O : B → B → A) (γ : B → B → B → A)
    (P : B → B → A) (g h k : B) :=
  P g h * act (O g h) (P (g*h) k) * γ g h k *
    (act (D g) (P h k) * act (act (D g) (O h k)) (P g (h*k)))⁻¹

def targetChange (O P : B → B → A) (g h k l : B) :=
  P g h * act (O g h) (P (g*h) k) * act (left O g h k) (P (g*h*k) l)

def sourceChange (D : B → A) (O P : B → B → A) (g h k l : B) :=
  act (H D g h) (P k l) * act (D g) (act (act (D h) (O k l)) (P h (k*l))) *
    act (act (D g) (right D O h k l)) (P g (h*(k*l)))

theorem via_three {a b c s t p q : A} (f : t*a = a*s) (h : p*c = c*q)
    (x y u v w j k : A) :
    (x*u*a*(y*v)⁻¹) * act y (v*s*b*(j*p)⁻¹) * (y*j*c*(w*k)⁻¹) =
      (x*u*t) * (a*b*c) * (w*k*q)⁻¹ := by
  calc
    _ = x*u*(a*s)*b*(p⁻¹*c)*(w*k)⁻¹ := by unfold act; group
    _ = _ := by
      have z : p⁻¹*c = c*q⁻¹ := by
        have v' := congrArg (fun z ↦ p⁻¹*z*q⁻¹) h
        simpa only [inv_mul_cancel_left,← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using v'.symm
      rw [← f,z]
      group

theorem via_two (x u t a w k q b j p : A) :
    act x (u*t*a*(j*p)⁻¹) * (x*j*p*b*(w*k*q)⁻¹) =
      (x*u*t)*(a*b)*(w*k*q)⁻¹ := by
  unfold act
  group

theorem edge_step (x f u a h y p b v q : A) (c : y = u*p*u⁻¹) (d : q = h*v*h⁻¹) :
    act x (f*u) * (x*p*a*v⁻¹) * (b*h)⁻¹ = x*f*y*(u*a*h⁻¹)*(b*q)⁻¹ := by
  rw [c,d]
  unfold act
  group

theorem common_frame {x y a b u : A} (z : a*b⁻¹ = u) (h : Commute u x) :
    x*a*y⁻¹ * (x*b*y⁻¹)⁻¹ = u := by
  calc
    _ = x*(a*b⁻¹)*x⁻¹ := by group
    _ = _ := by rw [z,h.symm.eq,mul_inv_cancel_right]

end Onsiteability.Pentagon
