/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import SolutionTrack1
import SolutionTrack2A
import SolutionWall
import Headline
import Gamma1Density.KnownExternalInputs

/-!
# Master Verification Barrel (`Solution.lean`)

Imports all three comparator-checked Table-A shards (`SolutionTrack1`, `SolutionTrack2A`,
`SolutionWall`), the raw-Mathlib showcase `Headline`, and the strictly segregated Table-B
classical prerequisites (`Gamma1Density.KnownExternalInputs`) so that a single invocation of
`lean4lean --fresh Solution` replays the entire transitive proof closure.
-/
