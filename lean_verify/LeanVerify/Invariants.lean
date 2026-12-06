import LeanVerify.Transitions
namespace LeanVerify
def virgil_gligor_aiSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= virgil_gligor_aiMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
