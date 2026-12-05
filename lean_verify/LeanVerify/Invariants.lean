import LeanVerify.Transitions
namespace LeanVerify
def threadSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= threadMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
