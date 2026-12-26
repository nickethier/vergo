import Model
import Trace
import WordArithmetic

open Machine

def pack (s : State) : BitVec 128 := s.f_hi ++ s.f_lo

def spec (x : BitVec 128) : Event → BitVec 128
  | .on_and m => x &&& pack m
  | .on_or m => x ||| pack m
  | .on_xor m => x ^^^ pack m
  | .on_addOne => x + 1
  | .on_not => ~~~x
  | .on_subOne => x - 1

def Contract : Prop :=
  ∀ s es, pack (Vergo.Trace.run step s es) = Vergo.Trace.run spec (pack s) es
