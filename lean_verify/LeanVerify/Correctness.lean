import LeanVerify.Security
namespace LeanVerify
theorem virgil_gligor_ai_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : virgil_gligor_aiMint st amt val = some st') :
    st'.totalSupply <= virgil_gligor_aiMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold virgil_gligor_aiMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem virgil_gligor_ai_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : virgil_gligor_aiMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold virgil_gligor_aiMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
