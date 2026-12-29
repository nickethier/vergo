package shop

import "strings"

func RuleCleanKeywordOneWord(word string, i int) bool {
	return !CleanKeyword(word) || i < 0 || i >= len(word) || word[i] != ' ' && word[i] != ','
}

func RuleCleanKeywordShort(word string) bool {
	return !CleanKeyword(word) || 0 < len(word) && len(word) <= 24
}

func RuleCleanKeywordASCII(word string) bool {
	return !CleanKeyword(word) || strings.IndexAny(word, "“”") < 0
}

func RuleKeywordsWithinLimit(have, words []string, limit int) bool {
	return len(have) > limit || len(AddKeywords(have, words, limit)) <= limit
}

func RuleKeywordsKeepOld(have, words []string, limit int) bool {
	return len(AddKeywords(have, words, limit)) >= len(have)
}

func RuleQueryFieldKnown(q string) bool {
	f := ReadQuery(q).Field
	return f == "" || f == "brand" || f == "color"
}

func RuleQueryTextShorter(q string) bool { return len(ReadQuery(q).Text) <= len(q) }

func RuleQueryExcludes(q string) bool {
	return ReadQuery(q).Exclude == strings.HasPrefix(q, "-")
}

func RuleQueryBrand(name string) bool {
	return ReadQuery("brand:"+name) == PageQuery{Field: "brand", Text: name}
}

func RuleFileTypeAtEnd(name string) bool { return strings.HasSuffix(name, FileType(name)) }

func RuleFileTypeOneDot(name string) bool { return !strings.ContainsAny(FileType(name), "./") }

func RuleFileTypeNotEmpty(name string) bool {
	return !strings.Contains(name, ".") || FileType(name) != ""
}
