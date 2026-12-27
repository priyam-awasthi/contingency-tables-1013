/- December 2026 extension by Priyam Awasthi with Google Antigravity.
This revision tightens the coefficient from 1288 to 1013.211837 at exponent 17.
The following author note describes the upstream 1288 submission. -/
/- Jerry Jiaheng Chen (@CubeJerry) is the primary author of this submission,
with assistance from Antigravity (Google DeepMind).

Builds on Luka Spinoti's joint count (Submission/Joint), Max Petersen's repair
and localization refinements (Submission/Math115), EcoDataLab's ideal-chain
formalization, and OpenAI result #115 (Submission/OAI).
See README.md, NOTICE, and LICENSE. -/
/- Copyright (c) 2026 Jerry Jiaheng Chen (@CubeJerry). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Breakthrough.TightBound

theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 ((1013211837 : ℚ) / 1000000) := by
  intro I J _ _ _ _ r c htotal H
  have h : (((1013211837 : ℚ) / 1000000 : ℚ) : ℝ) = (1013211837 : ℝ) / 1000000 := by norm_num
  rw [h]
  exact Breakthrough.TightBound.feasible_bound_1013 r c htotal H

#print axioms Race.bound
