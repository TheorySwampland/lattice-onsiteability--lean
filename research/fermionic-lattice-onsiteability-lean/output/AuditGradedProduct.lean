import Onsiteability.GradedProduct

open Onsiteability

#print Face.Letters.array
#print Face.initialCost
#print Face.Setup.firstPair
#print Face.Setup.target
#print Face.Setup.extended
#print Face.Setup.relative
#print Face.fullBits
#print SignWord.physical
#print Resolution.binary
#print PairPanel
#print PairPanel.supp
#print PairPanel.index
#print PairPanel.gate
#print PairPanel.program
#print PairPanel.Reads
#print PairPanel.Fits
#print Face.PhysicalPanel
#print Face.actualPairs
#print Plaquette.coord
#print Plaquette.meshEdges
#print Plaquette.diskEdges
#print Plaquette.rimEdges
#print Face.gradeWidth
#print Face.Wired
#print Face.fill
#print Face.partialFill
#print Face.currentEdges
#print Face.GradeRange
#print Plaquette.bottom
#print Plaquette.top
#print Plaquette.backHalf
#print Face.zoneBits
#print Face.arcBits
#print Face.residueDefect
#print Face.rimWord
#print Face.completeRim
#check @Face.Letters.target
#check @Face.Letters.exact_field
#check @Face.relative_column
#check @Face.Setup.firstPair_local
#check @Face.Setup.firstPair_schedule
#check @Face.Setup.relative_read
#check @Face.zone_chart
#check @Face.zone_register
#check @Face.Setup.Uses.relative_profile
#check @Face.Setup.target_zones
#check @Face.Setup.target_even
#check @SignWord.physical_zero
#check @SignWord.physical_sign
#check @BlockAction.physical_word
#check @Resolution.powered
#check @Resolution.power_distinguish
#check @Resolution.binary_right
#check @Resolution.binary_off
#check @Resolution.binary_local
#check @PairPanel.physical_local
#check @PairPanel.commutes
#check @PairPanel.valid
#check @PairPanel.gate_eq
#check @PairPanel.supported
#check @PairPanel.implement
#check @PairPanel.profile
#check @PairPanel.list_cut
#check @PairPanel.cut_eq
#check @PairPanel.agrees
#check @Face.pair_read
#check @Plaquette.coord_mem
#check @Plaquette.coord_reduce
#check @Plaquette.coord_id
#check @Plaquette.reduce_coord
#check @Plaquette.coord_plus
#check @Plaquette.centered_window
#check @Plaquette.coord_at
#check @Plaquette.plane_window
#check @Plaquette.coord_step
#check @Plaquette.sample_coord
#check @Plaquette.field_period
#check @Plaquette.field_step
#check @Plaquette.mesh_incidence
#check @Plaquette.round_box
#check @Plaquette.cells_iff
#check @Plaquette.hits_edge
#check @Plaquette.edge_box
#check @Plaquette.edge_clip
#check @Plaquette.side_hits
#check @Plaquette.side_box
#check @Plaquette.disk_active
#check @Plaquette.rim_active
#check @Plaquette.disk_incidence
#check @Plaquette.rim_incidence
#check @Plaquette.disk_full
#check @Plaquette.step_sample
#check @Plaquette.local_sample
#check @Plaquette.disk_test
#check @Plaquette.rim_test
#check @Face.grade_range
#check @Face.Wired.whole_read
#check @Face.Wired.disk_read
#check @Face.Wired.arc_read
#check @Plaquette.arc_split
#check @Plaquette.two_arcs
#check @Plaquette.whole_arc
#check @Plaquette.disk_coboundary
#check @Face.disk_profile
#check @Face.edge_profile
#check @Face.defect_profile
#check @Face.east_bits
#check @Face.whole_bits
#check @Face.rim_profile
#check @Face.rim_remainder
#check @Face.full_remainder
#print axioms Face.Letters.target
#print axioms Face.Letters.exact_field
#print axioms Face.relative_column
#print axioms Face.Setup.firstPair_local
#print axioms Face.Setup.firstPair_schedule
#print axioms Face.Setup.relative_read
#print axioms Face.zone_chart
#print axioms Face.zone_register
#print axioms Face.Setup.Uses.relative_profile
#print axioms Face.Setup.target_zones
#print axioms Face.Setup.target_even
#print axioms SignWord.physical_zero
#print axioms SignWord.physical_sign
#print axioms BlockAction.physical_word
#print axioms Resolution.powered
#print axioms Resolution.power_distinguish
#print axioms Resolution.binary_right
#print axioms Resolution.binary_off
#print axioms Resolution.binary_local
#print axioms PairPanel.physical_local
#print axioms PairPanel.commutes
#print axioms PairPanel.valid
#print axioms PairPanel.gate_eq
#print axioms PairPanel.supported
#print axioms PairPanel.implement
#print axioms PairPanel.profile
#print axioms PairPanel.list_cut
#print axioms PairPanel.cut_eq
#print axioms PairPanel.agrees
#print axioms Face.pair_read
#print axioms Plaquette.coord_mem
#print axioms Plaquette.coord_reduce
#print axioms Plaquette.coord_id
#print axioms Plaquette.reduce_coord
#print axioms Plaquette.coord_plus
#print axioms Plaquette.centered_window
#print axioms Plaquette.coord_at
#print axioms Plaquette.plane_window
#print axioms Plaquette.coord_step
#print axioms Plaquette.sample_coord
#print axioms Plaquette.field_period
#print axioms Plaquette.field_step
#print axioms Plaquette.mesh_incidence
#print axioms Plaquette.round_box
#print axioms Plaquette.cells_iff
#print axioms Plaquette.hits_edge
#print axioms Plaquette.edge_box
#print axioms Plaquette.edge_clip
#print axioms Plaquette.side_hits
#print axioms Plaquette.side_box
#print axioms Plaquette.disk_active
#print axioms Plaquette.rim_active
#print axioms Plaquette.disk_incidence
#print axioms Plaquette.rim_incidence
#print axioms Plaquette.disk_full
#print axioms Plaquette.step_sample
#print axioms Plaquette.local_sample
#print axioms Plaquette.disk_test
#print axioms Plaquette.rim_test
#print axioms Face.grade_range
#print axioms Face.Wired.whole_read
#print axioms Face.Wired.disk_read
#print axioms Face.Wired.arc_read
#print axioms Plaquette.arc_split
#print axioms Plaquette.two_arcs
#print axioms Plaquette.whole_arc
#print axioms Plaquette.disk_coboundary
#print axioms Face.disk_profile
#print axioms Face.edge_profile
#print axioms Face.defect_profile
#print axioms Face.east_bits
#print axioms Face.whole_bits
#print axioms Face.rim_profile
#print axioms Face.rim_remainder
#print axioms Face.full_remainder
