package shop

import (
	"strings"
	"unicode/utf8"
)

// Poster is a page for the shop window.
type Poster struct {
	width, height, margin, price, discount, footer int
	title, currency                                string
	framed, dated, priced, reduced                 bool
}

type PosterOption struct{ change func(*Poster) }

func WithPrice(cents int, currency string) PosterOption {
	return PosterOption{func(p *Poster) { p.price, p.currency, p.priced = cents, currency, true }}
}

func WithDiscount(percent int) PosterOption {
	percent = min(max(percent, 0), 100)
	return PosterOption{func(p *Poster) { p.discount, p.reduced = percent, percent > 0 }}
}

func WithTitle(title string) PosterOption {
	if title == "" {
		title = "Offer"
	}
	return PosterOption{func(p *Poster) { p.title = title }}
}

func NewPoster(width, height int, options ...PosterOption) Poster {
	p := Poster{width: width, height: height}
	if width > 1000 {
		p.margin, p.framed = 40, true
	}
	for _, o := range options {
		if o.change != nil {
			o.change(&p)
		}
	}
	return p
}

func (p Poster) Width() int  { return p.width }
func (p Poster) Height() int { return p.height }

func (p Poster) Margin() int {
	if p.framed {
		return p.margin
	}
	return 10
}

func (p Poster) Title() string {
	if p.title == "" {
		return "Offer"
	}
	return p.title
}

func (p Poster) Price() (int, string) {
	if !p.priced {
		return 0, "EUR"
	}
	return p.price, p.currency
}

func (p Poster) Discount() int {
	if p.reduced {
		return p.discount
	}
	return 0
}

const more = "…"

// PosterLine shortens a line for the printer, which counts bytes, and says so if
// there is room for that.
func PosterLine(s string, limit int) string {
	if limit <= 0 {
		return ""
	}
	cut := len(s) > limit
	if cut {
		s = s[:limit]
	}
	line := strings.ToValidUTF8(s, "")
	if !cut {
		return line
	}
	if limit < len(more) {
		for len(line) > limit {
			_, size := utf8.DecodeLastRuneInString(line)
			line = line[:len(line)-size]
		}
		return line
	}
	for room := limit - len(more); len(line) > room; {
		_, size := utf8.DecodeLastRuneInString(line)
		line = line[:len(line)-size]
	}
	return line + more
}
