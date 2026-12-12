import Onsiteability.ReverseTest

open Onsiteability

#print Cut.Path
#print Cut.Blockwise
#print Cut.Triple

#check @Cut.Normalizes.sign
#check @Cut.Normalizes.inner_even
#check @Cut.bond_choice
#check @Cut.Path.sweep
#check @Cut.Path.block_layer
#check @Cut.close_parity
#check @Cut.Path.open_strip
#check @Cut.Path.ring
#check @Cut.reverse_test
#check @Cut.direct_gate
#print axioms Cut.Normalizes.sign
#print axioms Cut.Normalizes.inner_even
#print axioms Cut.bond_choice
#print axioms Cut.Path.sweep
#print axioms Cut.Path.block_layer
#print axioms Cut.close_parity
#print axioms Cut.Path.open_strip
#print axioms Cut.Path.ring
#print axioms Cut.reverse_test
#print axioms Cut.direct_gate
