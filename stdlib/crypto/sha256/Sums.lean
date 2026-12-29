import Model
import Target

-- SHA-256 as FIPS 180-4 defines it. The section numbers are those of the standard.
namespace SHA256

abbrev Byte := BitVec 8
abbrev Word := BitVec 32

-- 4.1.2, functions
def ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigSigma0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def bigSigma1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def smallSigma0 (x : Word) : Word := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3
def smallSigma1 (x : Word) : Word := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

-- 4.2.2, constants
def K : List Word :=
  [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
    0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
    0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

-- 5.1.1, padding: a bit 1, bits 0 up to 8 bytes before the end of a block of 64
-- bytes, and the number of bits of the message in 8 bytes. The standard has only
-- messages with fewer than 2^64 bits. For a longer one, this keeps the lowest 64
-- bits of that number, as Go does.
def lengthBytes (n : BitVec 64) : List Byte :=
  [n >>> 56, n >>> 48, n >>> 40, n >>> 32, n >>> 24, n >>> 16, n >>> 8, n].map (·.setWidth 8)
def pad (message : List Byte) : List Byte :=
  message ++ [0x80] ++ List.replicate ((119 - message.length % 64) % 64) 0 ++
    lengthBytes (BitVec.ofNat 64 (8 * message.length))

-- The eight words a to h of 6.2, which are also the hash value.
structure State where
  (a b c d e f g h : Word)

-- 5.3.3, the first hash value
def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

-- Word t of a block. The first byte is the highest one.
def word (block : List Byte) (t : Nat) : Word :=
  block.getD (4 * t) 0 ++ block.getD (4 * t + 1) 0 ++ block.getD (4 * t + 2) 0 ++ block.getD (4 * t + 3) 0

-- 6.2.2, step 1: the message schedule
def W (block : List Byte) (t : Nat) : Word :=
  if t < 16 then word block t
  else smallSigma1 (W block (t - 2)) + W block (t - 7) + smallSigma0 (W block (t - 15)) + W block (t - 16)

-- 6.2.2, step 3: one of the 64 rounds
def round (block : List Byte) (s : State) (t : Nat) : State :=
  let t1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + K.getD t 0 + W block t
  let t2 := bigSigma0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

-- 6.2.2, steps 2 to 4: the next hash value
def compress (h : State) (block : List Byte) : State :=
  let s := (List.range 64).foldl (round block) h
  ⟨s.a + h.a, s.b + h.b, s.c + h.c, s.d + h.d, s.e + h.e, s.f + h.f, s.g + h.g, s.h + h.h⟩

-- The hash value after the first n blocks of a text.
def hashBlocks : Nat → State → List Byte → State
  | 0, h, _ => h
  | n + 1, h, text => hashBlocks n (compress h (text.take 64)) (text.drop 64)

def wordBytes (w : Word) : List Byte :=
  [w >>> 24, w >>> 16, w >>> 8, w].map (·.setWidth 8)
def stateBytes (s : State) : List Byte :=
  [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].flatMap wordBytes

def sha256 (message : List Byte) : List Byte :=
  let text := pad message
  stateBytes (hashBlocks (text.length / 64) initial text)

end SHA256

-- This is about digest.go in this directory, which is Go's source after a few edits
-- that sha256_test.go explains, and about Sums in sha256.go.
--
-- Sums writes the pieces to one hash and asks for the checksum after each piece. The
-- result number i is the SHA-256 checksum of the first i+1 pieces put together. So it
-- depends only on the bytes, not on how they are divided, and asking for a checksum
-- does not change the ones after it.
--
-- The bounds say that the number of pieces and the length of each piece fit an int,
-- as in every Go program. Fuel limits the steps that the model may take, so this also
-- says that the code returns, and without a panic.
def Contract : Prop :=
  ∀ pieces : List (List (BitVec 8)),
    pieces.length < Target.intLimit → (∀ p ∈ pieces, p.length < Target.intLimit) →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      implementation pieces fuel =
        .done ((List.range pieces.length).map fun i => SHA256.sha256 (pieces.take (i + 1)).flatten)
