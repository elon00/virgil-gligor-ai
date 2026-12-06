import LeanVerify.Invariants
namespace LeanVerify
theorem virgil_gligor_ai_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : virgil_gligor_aiMint st amt val = none := by
  simp [virgil_gligor_aiMint, hLock]

theorem virgil_gligor_ai_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * virgil_gligor_aiUnitCostWei) : virgil_gligor_aiMint st amt val = none := by
  unfold virgil_gligor_aiMint
  simp [Nat.not_le_of_lt hUnder]

theorem virgil_gligor_ai_zero_owner_rejected (st : ContractState) :
    virgil_gligor_aiAcceptOwner st 0 = none := by
  simp [virgil_gligor_aiAcceptOwner]
end LeanVerify
