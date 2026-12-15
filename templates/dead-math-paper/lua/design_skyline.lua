-- design_skyline: horizon's pyramids, with the Cypher Stack logo standing among them.
-- Rule 90 pyramids stand on the bottom edge, as in horizon, and the left edge is
-- left bare. In the middle of the foot a rule 30 automaton grows up out of the
-- edge through the shape of the logo and is dead outside it. Teal against the
-- indigo of the pyramids. No ground.

local F = require("sexy_frame")
local L = require("sexy_logo")
local A = require("sexy_ca")
local HZ = require("sexy_horizon")
local hex = require("sexy_ink").hex

local D = {}
D.frame = true
D.inset = 1.2
D.desc = "Horizon's rule 90 foot with the Cypher Stack logo as a rule 30 automaton in the middle of it, teal."
D.pal = { r90 = HZ.pal.r90, r30 = hex("#0e7c86") }

function D.draw(C, rng, env)
  local W, P = env.W, D.pal
  local c, R, NL = HZ.c, HZ.R, 52
  local n = math.floor(W / c)
  local g = A.evolve(90, n, R, HZ.foot_seeds(rng, n))
  HZ.draw_foot(C, rng, g, 0, n, W, P.r90)

  local f = A.field(30, L.grid(NL, NL), "up", 1, 0.07, rng)
  local x0, y0 = (W - NL * c) / 2, (R + 2) * c
  HZ.draw_cells(C, f, x0, y0, c, HZ.live, function() return F.tint(P.r30, 0.95) end)

  C.text(W - 0.7, 2.2, string.format("RULE 90  %d CELLS", n), { size = 3.4, col = F.grey, anchor = "se" })
  C.text(x0 + NL * c + 0.3, y0, "RULE 30", { size = 3.4, col = F.grey, anchor = "sw" })
end

return D
