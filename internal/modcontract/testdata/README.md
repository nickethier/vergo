# MC0 quota expectations

Select the production packages quota and client with their test declarations. Add mutants for negative controls. The contract package here stands in for the future marker package. Its empty methods do no verification.

| Declaration | Target | Input domain | Guarantee |
|---|---|---|---|
| ContractRemaining | quota.Remaining by suffix | used <= limit | result == limit - used |
| ContractBalance | quota.Left by explicit For | used <= limit | result == limit - used |

For each target expect predicate safety for both clauses and an implementation root for normal completion with the guarantee. Both domains have witness (0, 0). The caller roots in [quotaCalls](../fixtures_test.go) bind the evaluated arguments positionally. Preserve every occurrence even when roots share a logical claim.

- Left inherits its declared input domain. Guarded → Left → Remaining needs both site proofs and audited implementation evidence for each summary used.
- Allocate's second site needs the first site's proof plus Remaining's checked guarantee when using summaries. The two guards then establish that the sum fits and stays within limit.
- All four negative cases reach Remaining with arguments (0, 1). Replay the caller inputs at the designated site, including Discard and Reversed whose return values alone cannot expose the violation.
- Deleting either Allocate occurrence must invalidate coverage. Substituting Left's theorem for Remaining's must fail target validation even when the predicates agree.

Native execution checks example outcomes only. Site replay and proof checking are future acceptance criteria.
