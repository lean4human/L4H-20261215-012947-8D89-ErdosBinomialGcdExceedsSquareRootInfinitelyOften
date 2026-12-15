import Target
import Erdos700.Main

-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/ukniusanqian-alt/erdos700-lean/blob/d664a291869092318f0620118a64076a312cc6ea/Solution.lean
-- Palomar registration by ukniusanqian-alt. Formal proof written by Claude Fable 5.2 in Claude Code,
-- following Adam Tresmontant’s elementary argument (https://erdosproblemaday.com/submission/yzwb6a).
-- The definition and statement originate in google-deepmind/formal-conjectures (Apache-2.0).
-- Modified for 8D89: use the frozen proposition and the relocated theorem.

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  exact Erdos700Proof.parts_ii
