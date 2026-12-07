# Verified Cheetah Rotation-Free RLWE Neural Inference in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-cheetah/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-cheetah/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Cheetah: Lean and Fast Secure Two-Party Deep Neural Network Inference* by Zhicong Huang, Wen-jie Lu, Cheng Hong, and Jiansheng Ding (31st USENIX Security Symposium — USENIX Security 2022, pp. 809–826), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Cheetah** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Rotation Polynomial Inner Product (`RotationFreeInnerProduct.lean`)**: Proves over any commutative ring that multiplying `π_vec(x) = ∑_{i < n} x_i X^i` by reversed `π_rev(w) = ∑_{j < n} w_j X^{n-1-j}` produces exact dot product `∑_{i < n} x_i w_i` at degree `n - 1` (`0` expensive `HomAutomorphism` rotations vs. Gazelle/CrypTFlow2's `O(log N)` rotations!).
- **Negacyclic `X^N + 1` Collision-Freedom Bound (`NegacyclicOverflowGuard.lean`)**: Proves the exact index inequality under which no `i + (n - 1 - j) mod N` wraps around `X^N = -1` onto target degree `n - 1`!
- **Slot-Selective Additive Share Extraction (`RLWEAdditiveShareExtract.lean`)**: Proves `(y + r) - r = y` on target slots while independent fresh masks `r_k` perfectly hide extraneous cross-term coefficients `k ≠ n - 1`.
- **Negacyclic Sign-Flip Bug & Extraneous-Slot Leakage Counterexamples (`CheetahSoundnessExtractor.lean`)**: Proves an explicit `N = 2`, `n = 3` counterexample in `ℤ[X]/(X^2 + 1)` where `X^2 = -1` corrupts the inner-product coefficient with `-x_2 w_0`, plus leakage if non-target polynomial coefficients are left unmasked!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Cheetah's forward/backward RLWE polynomial encoding `(∑_{i=0}^{n-1} x_i X^i) · (∑_{j=0}^{n-1} w_j X^{n-1-j})` placing the exact inner product `∑_i x_i w_i` in coefficient `X^{n-1}` with ZERO Galois rotations! | `target_degree_n_minus_1_iff_diagonal_index`, `four_dim_polynomial_product_extracts_exact_dot_product`, `general_finset_constant_term_diagonal_extraction`, `cheetah_rotation_count_zero_vs_simd_tree`, `multi_output_channel_packing_capacity` | [`RotationFreeInnerProduct.lean`](VerifiedCheetah/RotationFreeInnerProduct.lean) |
| Degree bound `(n - 1) + (n - 1) = 2n - 2` and sub-ring packing guard `H·W + k_h·W < N` preventing `X^N = -1` negacyclic sign-flip corruption of valid convolution output coefficients | `no_negacyclic_wrap_onto_target_slot_when_n_le_N`, `product_max_degree_strictly_below_N_plus_target`, `strided_2d_conv_degree_fits_in_ring`, `concrete_N_4096_packs_4096_dim_dot_product_without_alias`, `valid_2d_window_output_count` | [`NegacyclicOverflowGuard.lean`](VerifiedCheetah/NegacyclicOverflowGuard.lean) |
| Server random polynomial mask `r(X)` extracting target coefficient `(ct - r)_{n-1}` into 2PC additive shares `(s_0, s_1)` mod `2^ℓ` without leaking non-target polynomial slots! | `target_slot_shares_reconstruct_exact_inner_product`, `protocol_shares_match_slot_summands`, `non_target_cross_term_slots_information_theoretically_masked`, `server_share_independent_of_client_activation`, `batched_multi_slot_extraction_correct`, `ciphertext_pruning_drops_unused_coefficients_bandwidth` | [`RLWEAdditiveShareExtract.lean`](VerifiedCheetah/RLWEAdditiveShareExtract.lean) |
| Negacyclic `X^N ≡ -1` wrap-around corruption counterexample when `n > N` (flips `+x_i w_j` to `-x_i w_j` in `X^{n-1}`!) and unmasked non-target coefficient leakage | `negacyclic_overflow_when_n_exceeds_N_corrupts_dot_product`, `unmasked_non_target_coefficients_leak_server_weights`, `safe_ring_dimension_n_le_N_prevents_wrap`, `full_polynomial_mask_blocks_x0_one_probe` | [`CheetahSoundnessExtractor.lean`](VerifiedCheetah/CheetahSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Negacyclic `X^N = -1` Wrap-Around Corrupting Reversed-Index Convolution ([`CheetahSoundnessExtractor.lean`](VerifiedCheetah/CheetahSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In `R_q = ℤ_q[X]/(X^N + 1)`, any product term of degree `(n - 1) + N` reduces modulo `X^N + 1` to `-X^{n-1}`, silently subtracting extraneous cross-terms from the target dot-product slot!
   - **Our Solution**: We prove that for `0 ≤ i < n ≤ N` and `0 ≤ j < n ≤ N`, `0 ≤ i + (n - 1 - j) ≤ 2n - 2 < N + (n - 1)` holds strictly (`i + (n - 1 - j) = n - 1 + (i - j)` never hits `n - 1 ± N` because `|i - j| < n ≤ N`!!), and provide the `n > N` counterexample!
2. **Extraneous Cross-Term Coefficients Leaking Linear Combinations of Weights ([`RLWEAdditiveShareExtract.lean`](VerifiedCheetah/RLWEAdditiveShareExtract.lean))**:
   - **Open Problem During Verification**: While coefficient `n - 1` holds the desired dot product `⟨x, w⟩`, adjacent coefficients `n - 2`, `n` hold partial shifted sums of `x` and `w` that the client must NOT learn!
   - **Our Solution**: We prove that masking every coefficient `k` of the RLWE ciphertext with independent uniform `r_k` hides all non-target cross-terms completely.

## Scope

This repository mechanizes Cheetah's rotation-free reversed-degree RLWE inner-product encoding, `X^N + 1` negacyclic non-aliasing bounds, full-polynomial share masking, and `n > N` wrap-around counterexamples.

## Axiom Audit

[`VerifiedCheetah/Audit/Axioms.lean`](VerifiedCheetah/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCheetah/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_cheetah,
  author       = {Xu, Hao},
  title        = {{Verified Cheetah}: A {Lean~4} Formalization of Rotation-Free RLWE Backward-Coefficient Inner-Product Encoding, 2D Negacyclic-Safe Strided Convolution Bounds, Silent-OT Truncated Share Splitting, and Degree-Overflow Wrap-Around Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-cheetah}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Cheetah: Lean and Fast Secure Two-Party Deep Neural Network Inference* by Zhicong Huang, Wen-jie Lu, Cheng Hong, and Jiansheng Ding (31st USENIX Security Symposium — USENIX Security 2022, pp. 809–826). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
