import Onsiteability.PlaneRegisters

open Onsiteability

#print Blocking.TestFrame
#print Blocking.CoreAction
#print ScalarTrial
#print Resolution.fiberP
#print Plaquette.IsPattern
#print Plaquette.pin
#print Plaquette.fine
#print Registers
#check @Blocking.TestFrame.cut
#check @Blocking.TestFrame.cap
#check @triple_back
#check @ScalarTrial.cofinal
#check @Blocking.TestFrame.scalar
#check @Resolution.fiber_right
#check @Resolution.fiber_fix
#check @Resolution.fiber_absorb
#check @Resolution.fiber_select
#check @Plaquette.pattern_readout
#check @Plaquette.IsPattern.single
#check @Plaquette.IsPattern.distinguish
#check @Plaquette.IsPattern.transport
#check @Plaquette.pin_mem
#check @Plaquette.origin_plane
#check @Plaquette.IsPattern.fine_test
#check @Plaquette.IsPattern.coarse_test
#check @Plaquette.IsPattern.permute
#check @Plaquette.IsPattern.fine_shifts
#check @Plaquette.IsPattern.coarse_shifts
#check @Registers.select
#check @Registers.cut_moves
#check @Registers.retained
#print axioms Blocking.TestFrame.cut
#print axioms Blocking.TestFrame.cap
#print axioms triple_back
#print axioms ScalarTrial.cofinal
#print axioms Blocking.TestFrame.scalar
#print axioms Resolution.fiber_right
#print axioms Resolution.fiber_fix
#print axioms Resolution.fiber_absorb
#print axioms Resolution.fiber_select
#print axioms Plaquette.pattern_readout
#print axioms Plaquette.IsPattern.single
#print axioms Plaquette.IsPattern.distinguish
#print axioms Plaquette.IsPattern.transport
#print axioms Plaquette.pin_mem
#print axioms Plaquette.origin_plane
#print axioms Plaquette.IsPattern.fine_test
#print axioms Plaquette.IsPattern.coarse_test
#print axioms Plaquette.IsPattern.permute
#print axioms Plaquette.IsPattern.fine_shifts
#print axioms Plaquette.IsPattern.coarse_shifts
#print axioms Registers.select
#print axioms Registers.cut_moves
#print axioms Registers.retained
