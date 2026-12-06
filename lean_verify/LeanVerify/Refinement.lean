import LeanVerify.Correctness
namespace LeanVerify
def virgil_gligor_aiInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (virgil_gligor_aiMint virgil_gligor_aiInit 2 (2 * virgil_gligor_aiUnitCostWei)).isSome = true := by decide
example : virgil_gligor_aiMint { virgil_gligor_aiInit with locked := 2 } 1 virgil_gligor_aiUnitCostWei = none := by decide
example : virgil_gligor_aiAcceptOwner virgil_gligor_aiInit 0 = none := by decide
end LeanVerify
