/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Certificate/Cycle/Replay022.lean); changes are listed in PORTING.txt.

module

public import Sieve.Defs

/-! # Kernel check on one finite interval -/

public section

namespace LeanPool.Collatz.Certificate

theorem cycle_132000_138000 : kallFrom (cycCheck2 7281311744) 132000 6000 = true := by decide +kernel

end LeanPool.Collatz.Certificate
