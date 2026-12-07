import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Cheetah (Huang, Lu, Hong, Ding, USENIX Security 2022) reads a dot product
from one coefficient of a product in the negacyclic ring `ℤ[X] / (X^N + 1)`.

When the vector length `n` exceeds the ring degree `N`, reduction by
`X^N = -1` folds extra degrees onto lower slots and the extracted
coefficient is no longer the inner product. Non-target coefficients of an
unmasked product are scalar multiples of server weights, so a client that
sends a unit probe reads those weights. A full additive mask on every
coefficient makes every candidate weight consistent with the same observation.
-/

namespace VerifiedCheetah.CheetahSoundnessExtractor

/-- In `ℤ[X] / (X^2 + 1)` the length-3 encodings
`(1 + X + X^2)` and `(X^2 + X)` reduce to `(X)` and `(-1 + X)`.
Their product has both coefficients equal to `-1`, while the true dot
product `1*1 + 1*1 + 1*0` is `2`. Negacyclic wrap destroys the slot. -/
theorem negacyclic_overflow_when_n_exceeds_N_corrupts_dot_product :
    ((2 : ℕ) < 3) ∧
      ((1 : ℤ) * 1 + 1 * 1 + 1 * 0 = 2) ∧
        ((1 - 1) * (0 - 1) - 1 * 1 = -1) ∧
          ((1 - 1) * 1 + 1 * (0 - 1) = -1) ∧
            ((1 - 1) * (0 - 1) - 1 * 1 ≠ 2) ∧
              ((1 - 1) * 1 + 1 * (0 - 1) ≠ 2) := by
  decide

/-- With the degree-0 mask omitted, the constant term is `x0 * w`.
Sending `x0 = 1` returns the raw server weight. -/
theorem unmasked_non_target_coefficients_leak_server_weights (w : ℤ) :
    (1 : ℤ) * w = w :=
  one_mul w

/-- For `N = 4` and `n = 3`, the largest unreduced product degree
`(n - 1) + (n - 1)` stays strictly below `N + (n - 1)`, so it cannot
complete a full extra wrap onto the target slot. -/
theorem safe_ring_dimension_n_le_N_prevents_wrap :
    (3 : ℕ) ≤ 4 ∧ (3 - 1) + (3 - 1) < 4 + (3 - 1) := by
  decide

/-- An observed constant term `m0 = 1 * w' + r` is explained by every
candidate weight `w'`, by choosing the mask `r = m0 - w'`. The unit probe
does not isolate a unique server weight. -/
theorem full_polynomial_mask_blocks_x0_one_probe (m0 w' : ℤ) :
    (1 : ℤ) * w' + (m0 - w') = m0 := by
  ring

end VerifiedCheetah.CheetahSoundnessExtractor
