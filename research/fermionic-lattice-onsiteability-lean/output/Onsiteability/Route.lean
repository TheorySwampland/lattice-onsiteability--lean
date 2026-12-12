import Onsiteability.Circuit
import Mathlib.Logic.Relation

/-!
# Simple routes inside the declared support of a circuit

Connectivity suffices. Repeated vertices may be erased before any gates
are scheduled. The range test is exactly the one for a two-site gate.
-/

namespace Onsiteability

/-- A route never visits a vertex twice. -/
inductive Route (L r : ℕ) : Set Site → Site → Site → Prop where
  | stop {S : Set Site} {i : Site} (hi : i ∈ S) : Route L r S i i
  | step {S : Set Site} {i j k : Site} (hi : i ∈ S) (h : Small L r {i,j})
      (t : Route L r (S \ {i}) j k) : Route L r S i k

namespace Route

variable {L r : ℕ} {S T : Set Site} {i j k : Site}

theorem start (t : Route L r S i k) : i ∈ S := by cases t <;> assumption

theorem mono (t : Route L r S i k) (h : S ⊆ T) : Route L r T i k := by
  induction t generalizing T with
  | stop hi => exact .stop (h hi)
  | step hi hd _ ih => exact .step (h hi) hd (ih (fun _ p ↦ ⟨h p.1,p.2⟩))

/-- A vertex can be avoided, or we can start at its last visit. -/
theorem avoid (t : Route L r S j k) (i : Site) : Route L r S i k ∨ Route L r (S \ {i}) j k := by
  induction t with
  | @stop S j hj =>
    by_cases e : j = i
    · subst j
      exact .inl (.stop hj)
    · exact .inr (.stop ⟨hj,e⟩)
  | @step S j a k hj hd t ih =>
    by_cases e : j = i
    · subst j
      exact .inl (.step hj hd t)
    rcases ih with h | h
    · exact .inl (h.mono Set.sdiff_subset)
    · exact .inr (.step ⟨hj,e⟩ hd (h.mono (fun _ p ↦ ⟨⟨p.1.1,p.2⟩,p.1.2⟩)))

/-- Convert a walk of arbitrary length to a simple route. -/
theorem of_walk (hk : k ∈ S)
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ Small L r {a,b}) i k) :
    Route L r S i k := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .stop hk
  | @head x y h _ ih =>
    rcases ih.avoid x with t | t
    · exact t
    · exact .step h.1 h.2 t

end Route
end Onsiteability
