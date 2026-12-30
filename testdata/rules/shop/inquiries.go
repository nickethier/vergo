package shop

import "strings"

// Inquiry is a message between a customer and the shop. The same struct is used
// for questions and for answers.
type Inquiry struct {
	InquiryHeader
	Questions   []Question
	Answers     []string
	Attachments []Attachment
}

type InquiryHeader struct {
	Number   int
	Answered bool
	Urgent   bool
	Status   InquiryStatus
}

type InquiryStatus int

const (
	InquiryOpen InquiryStatus = iota
	InquiryDone
	InquiryUnknown
	InquiryInvalid
)

type Question struct {
	Article string
	Topic   string
}

// Attachment is anything that a message can carry.
type Attachment interface {
	Name() string
	Content() []byte
}

func NewInquiry(number int) *Inquiry {
	return &Inquiry{InquiryHeader: InquiryHeader{Number: number}}
}

func (m *Inquiry) Ask(article, topic string) *Inquiry {
	m.Questions = append(m.Questions, Question{Article: article, Topic: topic})
	return m
}

// AnswerTo makes m the answer to a question, which it repeats.
func (m *Inquiry) AnswerTo(q *Inquiry) *Inquiry {
	m.Number = q.Number
	m.Answered = true
	m.Status = InquiryDone
	if !m.Urgent {
		m.Urgent = q.Urgent
	}
	if len(q.Questions) > 0 {
		m.Questions = []Question{q.Questions[0]}
	}
	return m
}

func (m *Inquiry) Refuse(q *Inquiry, status InquiryStatus) *Inquiry {
	m.AnswerTo(q)
	m.Status = status
	m.Answers = nil
	return m
}

func (m *Inquiry) Say(line string) *Inquiry {
	line = strings.TrimSpace(line)
	if line == "" {
		return m
	}
	m.Answers = append(m.Answers, line)
	return m
}

// AnswerInquiry looks up the article that a customer asks about.
func AnswerInquiry(q *Inquiry, prices map[string]int) *Inquiry {
	m := new(Inquiry)
	if len(q.Questions) != 1 {
		return m.Refuse(q, InquiryInvalid)
	}
	ask := q.Questions[0]
	price, ok := prices[ask.Article]
	if !ok {
		return m.Refuse(q, InquiryUnknown).Say("We do not have this article.")
	}
	m.AnswerTo(q)
	switch ask.Topic {
	case "price":
		if price == 0 {
			m.Say("It is free.")
		} else {
			m.Say("It is not free.")
		}
	case "stock":
		m.Say("We have it.")
	default:
		return m.Refuse(q, InquiryInvalid)
	}
	return m
}

// ArticleQuery is built step by step.
type ArticleQuery struct {
	words    []string
	from, to int
	limit    int
	cheapest bool
}

func FindArticles(word string) *ArticleQuery {
	return (&ArticleQuery{limit: 20}).Word(word)
}

func (q *ArticleQuery) Word(word string) *ArticleQuery {
	if word != "" {
		q.words = append(q.words, word)
	}
	return q
}

func (q *ArticleQuery) Between(from, to int) *ArticleQuery {
	if from > to {
		from, to = to, from
	}
	q.from, q.to = from, to
	return q
}

func (q *ArticleQuery) Limit(n int) *ArticleQuery {
	if n <= 0 {
		return q
	}
	q.limit = min(n, 100)
	return q
}

func (q *ArticleQuery) Cheapest() *ArticleQuery {
	q.cheapest = true
	return q
}

func (q *ArticleQuery) Fits(price int) bool {
	return q.to == 0 || price >= q.from && price <= q.to
}

// Text is what the search page shows.
func (q *ArticleQuery) Text() string {
	out := strings.Join(q.words, " ")
	if q.cheapest {
		out += " cheapest"
	}
	return out
}
