import Model

-- Is4 returns for every address, and is true exactly for an IPv4 address. The
-- zone token is 1 for IPv4, 0 for an invalid address, and at least 2 for IPv6.
def Contract : Prop := ∀ ip, implementation ip = true ↔ ip.f_z = 1
