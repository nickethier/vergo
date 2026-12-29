package shop

// The answer has the number and the first question of the message.
func RuleAnswerRepeatsQuestion(number int, urgent bool, articles []string) bool {
	q := &Inquiry{InquiryHeader: InquiryHeader{Number: number, Urgent: urgent}}
	for _, a := range articles {
		q.Questions = append(q.Questions, Question{Article: a, Topic: "price"})
	}
	m := new(Inquiry).AnswerTo(q)
	if m.Number != number || !m.Answered || m.Urgent != urgent {
		return false
	}
	if len(articles) == 0 {
		return len(m.Questions) == 0
	}
	return len(m.Questions) == 1 && m.Questions[0].Article == articles[0]
}

func RuleAnswerKeepsOneQuestion(number int, a, b string) bool {
	q := NewInquiry(number).Ask(a, "price").Ask(b, "stock")
	m := new(Inquiry).AnswerTo(q)
	return len(m.Questions) == len(q.Questions)
}

func RuleRefusedHasNoAnswer(number int, article, line string) bool {
	q := NewInquiry(number).Ask(article, "price")
	m := NewInquiry(0).Say(line).Refuse(q, InquiryUnknown)
	return m.Number == number && m.Status == InquiryUnknown && len(m.Answers) == 0
}

// Both names mean the same message.
func RuleAnswerIsSameMessage(number int, urgent bool) bool {
	m := new(Inquiry)
	r := m.AnswerTo(NewInquiry(number))
	r.Urgent = urgent
	m.Number++
	return m.Urgent == urgent && r.Number == number+1
}

func RuleAnswerInquiryKeepsNumber(number int, article string, prices map[string]int) bool {
	m := AnswerInquiry(NewInquiry(number).Ask(article, "price"), prices)
	_, known := prices[article]
	return m.Number == number && m.Answered && (m.Status == InquiryDone) == known && len(m.Answers) == 1
}

func RuleAnswerInquiryNeedsQuestion(number int, prices map[string]int) bool {
	return AnswerInquiry(NewInquiry(number), prices).Status == InquiryInvalid
}

func RuleQueryLimitInRange(word string, n int) bool {
	q := FindArticles(word).Limit(n).Cheapest()
	return q.limit > 0 && q.limit <= 100 && q.cheapest
}

func RuleQueryRangeOrder(word string, from, to int) bool {
	q := FindArticles(word).Between(from, to)
	return q.from <= q.to && (q.Fits(from) || to == 0)
}

func RuleQueryFitsBounds(word string, from, to, price int) bool {
	q := FindArticles(word)
	if from > 0 {
		q = q.Between(from, to)
	}
	return !q.Fits(price) || from <= 0 || to <= 0 || price >= min(from, to)
}

func RuleQueryText(word, more string) bool {
	text := FindArticles(word).Word(more).Text()
	return len(text) >= len(word)+len(more)
}
