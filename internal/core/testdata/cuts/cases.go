package cuts

var Cases = [][2]string{{"", ""}, {"", "a"}, {"ab", "ab"}, {"ab", "a"}, {"ab", "b"}, {"aba", "a"}, {"a", "aa"}, {"\xffa\x00", "\xff"}, {"a\x00\xff", "\xff"}, {"abc", "bc"}, {"x", ""}}
