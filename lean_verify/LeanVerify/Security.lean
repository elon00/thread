import LeanVerify.Invariants
namespace LeanVerify
theorem thread_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : threadMint st amt val = none := by
  simp [threadMint, hLock]

theorem thread_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * threadUnitCostWei) : threadMint st amt val = none := by
  unfold threadMint
  simp [Nat.not_le_of_lt hUnder]

theorem thread_zero_owner_rejected (st : ContractState) :
    threadAcceptOwner st 0 = none := by
  simp [threadAcceptOwner]
end LeanVerify
