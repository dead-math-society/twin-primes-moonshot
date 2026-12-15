-- design_hilbertfoot: hilbertedge and horizon in one frame, with the Cypher Stack logo.
-- The rainbow Hilbert hairline runs down the left margin as in hilbertedge. Rule 90
-- pyramids stand on the bottom edge as in horizon, colored by their place across
-- the page on the same red to violet ramp. At the lower right a rule 30 automaton
-- grows up out of the foot through the shape of the logo and is dead outside it,
-- each cell colored by its place along a Hilbert curve through the logo's square.
-- No ground.

local F = require("sexy_frame")
local L = require("sexy_logo")
local A = require("sexy_ca")
local HZ = require("sexy_horizon")
local HE = require("design_hilbertedge")

local D = {}
D.frame = true
D.inset = HE.inset
D.desc = "Hilbertedge's rainbow margin and horizon's foot in rainbow, with the Cypher Stack logo as a rule 30 automaton at the lower right."
D.pal = {}

function D.draw(C, rng, env)
  HE.draw(C, rng, env)
  local W = env.W
  local c, R, NL = HZ.c, HZ.R, 52
  local n = math.floor(W / c)
  local phase = 0.07 * (env.seed - 1)
  local g = A.evolve(90, n, R, HZ.foot_seeds(rng, n))
  HZ.draw_foot(C, rng, g, 0, n, W, function(x) return F.rainbow((x / W + phase) % 1) end)

  local f = A.field(30, L.grid(NL, NL), "up", 1, 0.07, rng)
  local t = L.order(NL)
  HZ.draw_cells(C, f, W - 0.6 - NL * c, (R + 2) * c, c, HZ.live,
    function(i, j) return F.tint(F.rainbow((t[j][i] + phase) % 1), 0.95) end)
  C.text(W - 0.7 - NL * c - 0.3, (R + 2) * c, "RULE 30", { size = 3.4, col = F.grey, anchor = "se" })
end

return D
