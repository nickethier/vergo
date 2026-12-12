# E — When may mutation become a value transformation?

**Question.** How often can we prove a useful local isolation condition without a general Go heap?

**Build.** Compare a conservative freshness and escape rule for K5 with a tiny reference heap for K6 and K7. Represent allocation identity, offset, length and capacity. Model the observable effect of append with and without spare capacity. Add a helper that leaks a reference and a case with disjoint views of the same allocation. Require the fast path to explain its justification or refuse the transformation.

**Measure.** Report a case matrix of safe lifts, correctly rejected lifts, unnecessary rejections and unsound acceptances. Compare return values and caller-visible memory. Where practical, enumerate valid subviews of backing arrays of length zero through four, including nil separately. State the limits of the enumeration.

**Decision.** One unsound acceptance disqualifies that rule. A checked local freshness rule is sufficient for an isolated-buffer milestone. If the rule is only tested, expose it as trusted or keep mutation out. Choose explicit heap support only if target workloads require it. Deliver minimized alias witnesses and a proposed effect summary.

Read sections 2–4 and 6 of the full plan. Return the common evidence packet in results/E/.
