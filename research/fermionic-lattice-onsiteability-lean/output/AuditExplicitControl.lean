import Onsiteability.BlockGeometry

open Onsiteability

#print Face.gathered
#print Face.incidenceAt
#print Face.modeAt
#print Face.blockUnit
#print Face.blockGate
#print Face.Setup.explicitControl
#print Face.ScalarLaw
#print Face.Bounds
#print Face.ReadsAt
#check @Parallel.reorder
#check @Piece.group
#check @Texture.unit_piece
#check @Face.Setup.Uses.gathered_piece
#check @Face.adjust_piece
#check @Face.Setup.rotate_mode
#check @Face.Setup.Uses.block_unit_piece
#check @Face.Setup.Uses.block_unit
#check @Face.Setup.Uses.explicit_at
#check @Face.Setup.Uses.explicit_scalar
#check @Face.Setup.Uses.explicit_law
#check @Face.bounds
#check @Face.incidence_window
#check @Face.correction_window
#check @Face.ReadsAt.block
#check @Face.tile_window
#check @Face.arena_window
#check @Face.constituent_window
#check @Face.zones_window
#print axioms Parallel.reorder
#print axioms Piece.group
#print axioms Texture.unit_piece
#print axioms Face.Setup.Uses.gathered_piece
#print axioms Face.adjust_piece
#print axioms Face.Setup.rotate_mode
#print axioms Face.Setup.Uses.block_unit_piece
#print axioms Face.Setup.Uses.block_unit
#print axioms Face.Setup.Uses.explicit_at
#print axioms Face.Setup.Uses.explicit_scalar
#print axioms Face.Setup.Uses.explicit_law
#print axioms Face.bounds
#print axioms Face.incidence_window
#print axioms Face.correction_window
#print axioms Face.ReadsAt.block
#print axioms Face.tile_window
#print axioms Face.arena_window
#print axioms Face.constituent_window
#print axioms Face.zones_window
