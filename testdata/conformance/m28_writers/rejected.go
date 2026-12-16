package writers

var global *Account

func leak(a, b *Account)   { global = b }
func Escape(a, b *Account) { leak(a, b) }
func conditional(a, b *Account) {
	if a.Balance > 0 {
		b.Balance++
	}
}
func Branch(a, b *Account)  { conditional(a, b) }
func nested(a, b *Account)  { move(a, b, 1) }
func Forward(a, b *Account) { nested(a, b) }
func Local(a, b *Account)   { move(a, new(Account), 1) }
