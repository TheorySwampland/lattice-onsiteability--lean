import Onsiteability.Bare

open Onsiteability
#print After.Available
#print After.Initial
#print After.extended
#print After.Test
#print After.Vanishing
#print After.Claim
#print Bare.Agrees
#print Bare.Vanishing
#print Bare.Claim
#check @After.Available.full_parity
#check @After.Test.col
#check @After.Vanishing.col
#check @After.Vanishing.allow_boson
#check @Bare.Agrees.original
#check @Bare.Vanishing.after
#check @Bare.Vanishing.spectator
#print axioms After.Available.full_parity
#print axioms After.Test.col
#print axioms After.Vanishing.col
#print axioms After.Vanishing.allow_boson
#print axioms Bare.Agrees.original
#print axioms Bare.Vanishing.after
#print axioms Bare.Vanishing.spectator
