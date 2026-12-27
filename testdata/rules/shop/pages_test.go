package shop

func RuleResultPageFits(results []int, page, size int) bool {
	return len(ResultPage(results, page, size)) <= max(size, 0)
}

func RuleResultPageStart(results []int, page, size int) bool {
	out := ResultPage(results, page, size)
	return len(out) == 0 || out[0] == results[page*size]
}

func RulePreviewPageFits(results []int, page, size int) bool {
	return len(PreviewPage(results, page, size)) <= max(size, 0)
}
