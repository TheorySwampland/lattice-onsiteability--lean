import Onsiteability.ControlAssembly

open Onsiteability

#print Executes
#print Face.Reader
#print Face.reach
#print Face.colorsPeriod
#print Face.totalCost
#check @disjoint_order
#check @schedule_selection
#check @Face.Reader.schedule
#check @Executes.mul
#check @Face.Setup.first_schedule
#check @Face.Setup.second_schedule
#check @Face.zones_cell
#check @Face.pair_cell
#check @Face.Reader.pair_schedule
#check @Face.Setup.Uses.last_schedule
#check @Face.Setup.Uses.assembly
#check @Face.Setup.Uses.scheduled_scalar
#print axioms disjoint_order
#print axioms schedule_selection
#print axioms Face.Reader.schedule
#print axioms Executes.mul
#print axioms Face.Setup.first_schedule
#print axioms Face.Setup.second_schedule
#print axioms Face.zones_cell
#print axioms Face.pair_cell
#print axioms Face.Reader.pair_schedule
#print axioms Face.Setup.Uses.last_schedule
#print axioms Face.Setup.Uses.assembly
#print axioms Face.Setup.Uses.scheduled_scalar
