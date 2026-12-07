import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Cheetah (Huang, Lu, Hong, Ding, USENIX Security 2022) multiplies a forward
input encoding by a backward weight encoding in the negacyclic ring
`R[X] / (X^N + 1)`.

The product coefficient of `X^{i + (n - 1 - j)}` is the pair `(x_i, w_j)`.
Reduction modulo `X^N + 1` identifies degrees that differ by a multiple of `N`
(and flips the sign). Whenever `n ≤ N`, every pair with `i, j < n` has
unreduced degree strictly below `N + (n - 1)`, so it lands on the target slot
`n - 1` only on the diagonal `i = j`. No off-diagonal pair aliases that slot.
-/

namespace VerifiedCheetah.NegacyclicOverflowGuard

/-- No pair `(i, j)` with `i, j < n ≤ N` wraps modulo `N` onto the target
degree `n - 1` unless `i = j`. -/
theorem no_negacyclic_wrap_onto_target_slot_when_n_le_N
    (n N i j : ℕ) (hi : i < n) (hj : j < n) (hn : n ≤ N)
    (h : (i + (n - 1 - j)) % N = (n - 1) % N) : i = j := by
  have h_max : i + (n - 1 - j) < N + (n - 1) := by omega
  by_cases hn0 : n = 0
  · omega
  · have hltTarget : n - 1 < N := by omega
    have htarget : (n - 1) % N = n - 1 := Nat.mod_eq_of_lt hltTarget
    rw [htarget] at h
    by_cases hlt : i + (n - 1 - j) < N
    · rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have hle : N ≤ i + (n - 1 - j) := Nat.le_of_not_lt hlt
      have hmod :
          (i + (n - 1 - j)) % N = (i + (n - 1 - j) - N) % N :=
        Nat.mod_eq_sub_mod hle
      have hsub : i + (n - 1 - j) - N < N := by omega
      rw [hmod, Nat.mod_eq_of_lt hsub] at h
      omega

/-- Unreduced product degrees stay strictly below one full wrap past the
target slot. -/
theorem product_max_degree_strictly_below_N_plus_target
    (n N i j : ℕ) (hi : i < n) (hj : j < n) (hn : n ≤ N) :
    i + (n - 1 - j) < N + (n - 1) := by
  omega

/-- A row-major pixel `(r, c)` in an `H × W` image fits in ring degree `N`
whenever the image itself fits. -/
theorem strided_2d_conv_degree_fits_in_ring
    (H W N r c : ℕ) (hHW : H * W ≤ N) (hr : r < H) (hc : c < W) :
    r * W + c < N := by
  have hr1 : r + 1 ≤ H := Nat.succ_le_of_lt hr
  have : (r + 1) * W ≤ H * W := Nat.mul_le_mul_right W hr1
  nlinarith

/-- A length-4096 dot product inside a degree-4096 negacyclic ring never
reaches a second copy of the target degree `4095`. -/
theorem concrete_N_4096_packs_4096_dim_dot_product_without_alias :
    (4095 + 4095) < 4096 + 4095 := by
  decide

/-- A `k × k` window on an `H × W` image with `k ≤ H` and `k ≤ W` produces
at least one output position. -/
theorem valid_2d_window_output_count
    (H W k : ℕ) (hkH : k ≤ H) (hkW : k ≤ W) :
    1 ≤ (H + 1 - k) * (W + 1 - k) := by
  have h1 : 1 ≤ H + 1 - k := by omega
  have h2 : 1 ≤ W + 1 - k := by omega
  nlinarith

end VerifiedCheetah.NegacyclicOverflowGuard
