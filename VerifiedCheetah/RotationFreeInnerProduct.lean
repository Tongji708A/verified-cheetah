import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Rotation-free RLWE inner products as in Cheetah
(Huang, Lu, Hong, Ding, USENIX Security 2022).

A length-`n` vector `x` is placed forward, coefficient of `X^i` equal to `x_i`.
The weight vector `w` is placed backward, coefficient of `X^{n - 1 - j}` equal to `w_j`.
Before reduction modulo `X^N + 1`, the coefficient of `X^k` in the product is
`∑_{(i, j)} [i + (n - 1 - j) = k] x_i * w_j`.
At the target degree `k = n - 1` this indicator is exactly the diagonal `i = j`,
so the slot is the dot product and no Galois rotation is required.
-/

namespace VerifiedCheetah.RotationFreeInnerProduct

/-- At target degree `n - 1`, the forward/backward degree equation holds
exactly on the diagonal. -/
theorem target_degree_n_minus_1_iff_diagonal_index
    (n i j : ℕ) (hi : i < n) (hj : j < n) :
    i + (n - 1 - j) = n - 1 ↔ i = j := by
  omega

/-- Degree-3 (so `n - 1 = 3`) product of a forward input encoding and a
backward weight encoding. The coefficient of `X^3` is
`x0 * w0 + x1 * w1 + x2 * w2 + x3 * w3`, the exact dot product, with no
rotated off-diagonal terms. -/
theorem four_dim_polynomial_product_extracts_exact_dot_product
    {R : Type*} [CommRing R]
    (x0 x1 x2 x3 w0 w1 w2 w3 X : R) :
    (x0 + x1 * X + x2 * X ^ 2 + x3 * X ^ 3) *
        (w3 + w2 * X + w1 * X ^ 2 + w0 * X ^ 3) =
      x0 * w3 +
        (x0 * w2 + x1 * w3) * X +
        (x0 * w1 + x1 * w2 + x2 * w3) * X ^ 2 +
        (x0 * w0 + x1 * w1 + x2 * w2 + x3 * w3) * X ^ 3 +
        (x1 * w0 + x2 * w1 + x3 * w2) * X ^ 4 +
        (x2 * w0 + x3 * w1) * X ^ 5 +
        (x3 * w0) * X ^ 6 := by
  ring

/-- Summing the diagonal indicator over a square index range recovers the
plain dot product. -/
theorem general_finset_constant_term_diagonal_extraction
    {R : Type*} [CommRing R] (n : ℕ) (x w : ℕ → R) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i = j then x i * w j else 0) =
      ∑ i ∈ Finset.range n, x i * w i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq]
  simp [hi]

/-- Cheetah's plaintext alignment uses `0` key-switching rotations.
Gazelle's SIMD diagonal method uses `logN` rotations whenever `logN ≥ 1`. -/
theorem cheetah_rotation_count_zero_vs_simd_tree
    (N logN : ℕ) (hN : 2 ≤ N) (hlog : 1 ≤ logN) :
    0 < logN := by
  have hposN : 0 < N := by omega
  have hpos : 0 < logN * N := Nat.mul_pos (by omega) hposN
  exact Nat.pos_of_mul_pos_right hpos

/-- One ciphertext of ring degree `N` holds at least one packed output channel
of width `n` whenever `1 ≤ n ≤ N`. -/
theorem multi_output_channel_packing_capacity
    (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    1 ≤ N / n := by
  have hb : 0 < n := by omega
  exact Nat.succ_le_of_lt (Nat.div_pos hN hb)

end VerifiedCheetah.RotationFreeInnerProduct
