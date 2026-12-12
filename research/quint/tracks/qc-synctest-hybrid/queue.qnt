module queue {
  // IDs are a, b, c and r; accepted/active/completed strings are sorted multisets.
  // Submit outcomes in launch order: p=pending, o=ok, c=canceled, d=duplicate.
  // Close outcome: -=not called, p=pending, o=ok.
  pure def row(label, queued, accepted, active, completed, submits, closeResult) = {
    label: label,
    want: { queued: queued, accepted: accepted, active: active,
      completed: completed, submits: submits, closeResult: closeResult },
  }
  pure val initial = row("init", 0, "", "", "", "", "-")
  pure val held = row("submit:a", 0, "a", "a", "", "o", "-")
  pure val full = row("submit:b", 1, "ab", "a", "", "oo", "-")

  // One worker, one buffer slot. No worker permit is released during cancellation.
  pure val cancelRows = List(held, full,
    row("submit:c", 1, "ab", "a", "", "oop", "-"),
    row("cancel:c", 1, "ab", "a", "", "ooc", "-"),
    row("close", 1, "ab", "a", "", "ooc", "p"))
  pure val drainRows = List(held, full,
    row("close", 1, "ab", "a", "", "oo", "p"),
    row("finish:a", 0, "ab", "b", "a", "oo", "p"),
    row("finish:b", 0, "ab", "", "ab", "oo", "o"))
  pure val serialRows = List(
    row("submit:r", 0, "r", "r", "", "o", "-"),
    row("retry:r", 0, "r", "r", "", "od", "-"),
    row("finish:r", 0, "r", "", "r", "od", "-"),
    row("close", 0, "r", "", "r", "od", "o"))
  pure val overlapRows = List(held, full,
    row("submit:r", 1, "ab", "a", "", "oop", "-"),
    row("retry:r", 1, "ab", "a", "", "oopd", "-"),
    row("finish:a", 1, "abr", "b", "a", "oood", "-"),
    row("finish:b", 0, "abr", "r", "ab", "oood", "-"),
    row("finish:r", 0, "abr", "", "abr", "oood", "-"),
    row("finish:r", 0, "abr", "", "abr", "oood", "-"),
    row("close", 0, "abr", "", "abr", "oood", "o"))

  var index: int
  var frame: { label: str, want: { queued: int, accepted: str, active: str,
    completed: str, submits: str, closeResult: str } }
  action init = all { index' = 0, frame' = initial }
  action advance(rows) = all {
    index < rows.length(),
    frame' = rows[index],
    index' = index + 1,
  }
  action cancel = advance(cancelRows)
  action drain = advance(drainRows)
  action serial = advance(serialRows)
  action overlap = advance(overlapRows)
}
