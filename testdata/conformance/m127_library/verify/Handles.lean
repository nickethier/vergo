import Model

-- The bus handles a topic if it is open and the map has the key, whatever the
-- function behind the key is.
def Contract : Prop :=
  ∀ (b : GoRecords.«Bus») (topic : List (BitVec 8)),
    implementation b topic = (b.«f_open» && b.«f_handlers».any fun entry => entry.1 == topic)
