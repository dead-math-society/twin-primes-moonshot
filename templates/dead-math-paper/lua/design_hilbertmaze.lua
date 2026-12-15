-- design_hilbertmaze: hilbertedge, with the Cypher Stack logo grown as a maze.
-- The rainbow Hilbert hairline runs down the left margin as in hilbertedge. At the
-- lower right corner a Life-like automaton, B3/S12345 (the maze rule), is started
-- as a soup inside the shape of the logo and run for 45 generations. Cells outside
-- the shape stay dead, so the corridors close along the edge of the chevron and the
-- diamond. Each live cell takes its color from its place along a Hilbert curve
-- through the logo's square, the same red to violet as the margin. No ground.

local F = require("sexy_frame")
local L = require("sexy_logo")
local A = require("sexy_ca")
local HZ = require("sexy_horizon")
local HE = require("design_hilbertedge")

local D = {}
D.frame = true
D.inset = HE.inset
D.desc = "Hilbertedge's rainbow margin, with the Cypher Stack logo as a rainbow maze (B3/S12345) at the lower right."
D.pal = {}

function D.draw(C, rng, env)
  HE.draw(C, rng, env)
  local c, NL = 0.1, 58
  local mask = L.grid(NL, NL)
  local g = A.soup(rng, mask, 0.45)
  for _ = 1, 45 do g = A.life(g, mask, "3", "12345") end
  local t, phase = L.order(NL), 0.07 * (env.seed - 1)
  HZ.draw_cells(C, g, env.W - 0.9 - NL * c, 0.9, c, HZ.live,
    function(i, j) return F.tint(F.rainbow((t[j][i] + phase) % 1), 0.95) end)
  C.text(env.W - 0.9 - NL * c - 0.3, 0.9, "B3/S12345", { size = 3.4, col = F.grey, anchor = "se" })
end

return D
