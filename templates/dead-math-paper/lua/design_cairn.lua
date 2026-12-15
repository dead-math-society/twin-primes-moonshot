-- design_cairn: horizon's pyramids, with the Cypher Stack logo grown from the left edge.
-- Rule 90 pyramids stand on the bottom edge, as in horizon, and nothing else rises
-- from the foot. Low on the left edge a rule 150 automaton runs rightward from
-- the page edge through the shape of the logo and is dead outside it, so the chevron
-- starts at the margin and the diamond is the last thing it reaches. Violet
-- against the indigo of the pyramids. No ground.

local F = require("sexy_frame")
local L = require("sexy_logo")
local A = require("sexy_ca")
local HZ = require("sexy_horizon")
local hex = require("sexy_ink").hex

local D = {}
D.frame = true
D.inset = 1.2
D.desc = "Horizon's rule 90 foot with the Cypher Stack logo as a rule 150 automaton running right from the left edge, violet."
D.pal = { r90 = HZ.pal.r90, r150 = hex("#6a2c91") }

function D.draw(C, rng, env)
  local W, P = env.W, D.pal
  local c, R, NL = HZ.c, HZ.R, 46
  local n = math.floor(W / c)
  local g = A.evolve(90, n, R, HZ.foot_seeds(rng, n))
  HZ.draw_foot(C, rng, g, 0, n, W, P.r90)

  local f = A.field(150, L.grid(NL, NL), "right", 1, 0.04, rng)
  local x0, y0 = 0.5, 3.4
  HZ.draw_cells(C, f, x0, y0, c, HZ.live, function() return F.tint(P.r150, 0.95) end)

  C.text(W - 0.7, 2.2, string.format("RULE 90  %d CELLS", n), { size = 3.4, col = F.grey, anchor = "se" })
  C.text(x0, y0 + NL * c + 0.3, "RULE 150", { size = 3.4, col = F.grey, anchor = "sw" })
end

return D
