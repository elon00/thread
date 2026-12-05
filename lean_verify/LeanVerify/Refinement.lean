import LeanVerify.Correctness
namespace LeanVerify
def threadInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (threadMint threadInit 2 (2 * threadUnitCostWei)).isSome = true := by decide
example : threadMint { threadInit with locked := 2 } 1 threadUnitCostWei = none := by decide
example : threadAcceptOwner threadInit 0 = none := by decide
end LeanVerify
