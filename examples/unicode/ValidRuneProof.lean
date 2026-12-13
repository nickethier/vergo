import Contract

theorem proved : Contract := by
  intro r
  grind [implementation, UnicodeScalar.scalar, UnicodeScalar.surrogate]
