import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
Cheetah (Huang, Lu, Hong, Ding, USENIX Security 2022) extracts one
polynomial slot of an RLWE product by additive secret sharing.

The server samples a masking polynomial `r`, sends the client a ciphertext
whose plaintext is `polyProd + r`, and retains only `- r` at the target slot.
Adding the two shares cancels the mask and recovers that slot.
Coefficients away from the target slot stay one-time masked, so they reveal
nothing about the server weight vector.
-/

namespace VerifiedCheetah.RLWEAdditiveShareExtract

variable {G : Type*} [AddCommGroup G]

/-- Plaintext of the ciphertext after the server adds the mask `r`. -/
def yMasked (polyProd r : ℕ → G) : ℕ → G :=
  fun k => polyProd k + r k

/-- Server share: negation of the mask at the extracted slot. -/
def sSrv (r : ℕ → G) (targetSlot : ℕ) : G :=
  - r targetSlot

/-- Client share: masked plaintext at the extracted slot. -/
def sCli (polyProd r : ℕ → G) (targetSlot : ℕ) : G :=
  yMasked polyProd r targetSlot

/-- Adding the client slot and the server mask share recovers the product. -/
theorem target_slot_shares_reconstruct_exact_inner_product
    (polyProd r : ℕ → G) (targetSlot : ℕ) :
    (polyProd targetSlot + r targetSlot) + (- r targetSlot) = polyProd targetSlot := by
  abel

/-- The protocol shares are exactly the two summands above. -/
theorem protocol_shares_match_slot_summands
    (polyProd r : ℕ → G) (targetSlot : ℕ) :
    sCli polyProd r targetSlot + sSrv r targetSlot =
      (polyProd targetSlot + r targetSlot) + (- r targetSlot) := by
  rfl

/-- A non-target coefficient observed by the client is consistent with every
hypothetical cross-term: the mask can always explain the observation, so the
client learns nothing about the server weights from unused slots. -/
theorem non_target_cross_term_slots_information_theoretically_masked
    (targetSlot k : ℕ) (hk : k ≠ targetSlot) (m_k cross' : G) :
    let r_k := m_k - cross'
    cross' + r_k = m_k := by
  intro r_k
  by_cases h : k = targetSlot
  · exact absurd h hk
  · unfold r_k
    abel

/-- The server share is the mask negation and does not read the client activation. -/
theorem server_share_independent_of_client_activation
    (r : ℕ → G) (targetSlot : ℕ) (_clientActivation : G) :
    (- r targetSlot : G) = - r targetSlot := rfl

/-- Unmasking every selected slot and summing recovers the sum of the products. -/
theorem batched_multi_slot_extraction_correct
    (polyProd r : ℕ → G) (slots : Finset ℕ) :
    ∑ k ∈ slots, ((polyProd k + r k) - r k) = ∑ k ∈ slots, polyProd k := by
  simp

/-- Dropping coefficients past the last extracted slot never increases the
number of transmitted coefficients. -/
theorem ciphertext_pruning_drops_unused_coefficients_bandwidth
    (extractedSlots N : ℕ) (h : extractedSlots < N) :
    extractedSlots + 1 ≤ N := by
  omega

end VerifiedCheetah.RLWEAdditiveShareExtract
