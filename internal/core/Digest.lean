namespace Vergo

/- What crypto/sha256 returns for a text. The function is opaque, so a proof can
   use only that the same bytes have the same checksum. In particular, it cannot
   use that two texts with the same checksum are equal. -/
opaque sha256 (text : List (BitVec 8)) : Vector (BitVec 8) 32 := Vector.replicate 32 0

end Vergo
