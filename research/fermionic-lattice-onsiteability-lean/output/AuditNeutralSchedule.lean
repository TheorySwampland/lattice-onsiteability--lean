import Onsiteability.NeutralSchedule

open Onsiteability

#print ColumnAction
#print Profile
#print Neutral
#print NeutralOn
#print LabelArray
#print LabelArray.turns
#print LabelArray.back
#print LabelArray.ratio
#print LabelArray.test
#print LabelArray.resetKeys
#print LabelArray.rest
#print LabelArray.toggle
#print LabelArray.jump
#print LabelArray.prior
#print BlockChart
#print neutralCost
#check @SignWord.OnColumn.flip
#check @SignWord.OnColumn.turn
#check @BlockAction.trivial
#check @ColumnAction.separate
#check @ColumnAction.preserves
#check @ColumnAction.value
#check @ColumnAction.fixed
#check @ColumnAction.mul
#check @ColumnAction.inv
#check @ColumnAction.turn
#check @Profile.one
#check @Profile.const
#check @Profile.fixed
#check @Profile.mul
#check @Profile.inv
#check @Profile.turn
#check @Profile.by_action
#check @Profile.paired
#check @Profile.list
#check @Profile.neutral_mul
#check @Profile.neutral_list
#check @Neutral.append
#check @Neutral.cut
#check @Neutral.product
#check @Neutral.scheduled
#check @NeutralOn.implemented
#check @NeutralOn.mul
#check @NeutralOn.enlarge
#check @LabelArray.turns_local
#check @LabelArray.turns_at
#check @LabelArray.turns_shift
#check @LabelArray.turns_carries
#check @LabelArray.turns_agree
#check @LabelArray.key_reset
#check @ColumnAction.translate
#check @LabelArray.key_back
#check @LabelArray.ratio_columns
#check @LabelArray.test_columns
#check @LabelArray.test_fixed
#check @LabelArray.ratio_local
#check @LabelArray.ratio_trivial
#check @LabelArray.rest_apply
#check @LabelArray.rest_insert
#check @LabelArray.toggle_local
#check @LabelArray.toggle_same
#check @LabelArray.toggle_column
#check @LabelArray.step
#check @LabelArray.prior_head
#check @LabelArray.prior_tail
#check @LabelArray.rest_all
#check @LabelArray.rest_none
#check @LabelArray.chain
#check @LabelArray.telescope
#check @LabelArray.before_order
#check @layer_drop
#check @cutoff_drop
#check @schedule_drop
#check @Near.window_mem
#check @near_of_window
#check @window_self
#check @Travels.window
#check @LabelArray.reset_schedule
#check @BlockAction.scalar
#check @BlockAction.single
#check @BlockAction.active
#check @NeutralOn.phase_gate
#check @BlockChart.constant
#check @BlockChart.background
#check @Profile.neutral
#check @Profile.entire
#print axioms SignWord.OnColumn.flip
#print axioms SignWord.OnColumn.turn
#print axioms BlockAction.trivial
#print axioms ColumnAction.separate
#print axioms ColumnAction.preserves
#print axioms ColumnAction.value
#print axioms ColumnAction.fixed
#print axioms ColumnAction.mul
#print axioms ColumnAction.inv
#print axioms ColumnAction.turn
#print axioms Profile.one
#print axioms Profile.const
#print axioms Profile.fixed
#print axioms Profile.mul
#print axioms Profile.inv
#print axioms Profile.turn
#print axioms Profile.by_action
#print axioms Profile.paired
#print axioms Profile.list
#print axioms Profile.neutral_mul
#print axioms Profile.neutral_list
#print axioms Neutral.append
#print axioms Neutral.cut
#print axioms Neutral.product
#print axioms Neutral.scheduled
#print axioms NeutralOn.implemented
#print axioms NeutralOn.mul
#print axioms NeutralOn.enlarge
#print axioms LabelArray.turns_local
#print axioms LabelArray.turns_at
#print axioms LabelArray.turns_shift
#print axioms LabelArray.turns_carries
#print axioms LabelArray.turns_agree
#print axioms LabelArray.key_reset
#print axioms ColumnAction.translate
#print axioms LabelArray.key_back
#print axioms LabelArray.ratio_columns
#print axioms LabelArray.test_columns
#print axioms LabelArray.test_fixed
#print axioms LabelArray.ratio_local
#print axioms LabelArray.ratio_trivial
#print axioms LabelArray.rest_apply
#print axioms LabelArray.rest_insert
#print axioms LabelArray.toggle_local
#print axioms LabelArray.toggle_same
#print axioms LabelArray.toggle_column
#print axioms LabelArray.step
#print axioms LabelArray.prior_head
#print axioms LabelArray.prior_tail
#print axioms LabelArray.rest_all
#print axioms LabelArray.rest_none
#print axioms LabelArray.chain
#print axioms LabelArray.telescope
#print axioms LabelArray.before_order
#print axioms layer_drop
#print axioms cutoff_drop
#print axioms schedule_drop
#print axioms Near.window_mem
#print axioms near_of_window
#print axioms window_self
#print axioms Travels.window
#print axioms LabelArray.reset_schedule
#print axioms BlockAction.scalar
#print axioms BlockAction.single
#print axioms BlockAction.active
#print axioms NeutralOn.phase_gate
#print axioms BlockChart.constant
#print axioms BlockChart.background
#print axioms Profile.neutral
#print axioms Profile.entire
