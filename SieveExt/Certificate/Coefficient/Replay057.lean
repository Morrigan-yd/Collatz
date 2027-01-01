/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
-- Ported to Lean v4.37.1 from LeanPool/lean-pool at 9e920d20 (file LeanPool/Collatz/Certificate/Coefficient/Replay057.lean); changes are listed in PORTING.txt.

module

public import SieveExt.CoeffStopDefs

/-! # Kernel check on one finite interval -/

public section

namespace LeanPool.Collatz.Certificate

theorem coefficient_116736_118784 : kallFrom (cstCheck 1000) 116736 2048 = true := by decide +kernel

end LeanPool.Collatz.Certificate
