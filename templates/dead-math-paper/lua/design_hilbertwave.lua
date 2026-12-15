-- design_hilbertwave: hilbertedge, with the Cypher Stack logo as a cyclic automaton.
-- The rainbow Hilbert hairline runs down the left margin as in hilbertedge. Near
-- the right edge a cyclic automaton of five states, threshold 3 over a radius of 2,
-- is started at random inside the shape of the logo and run for 35 steps. Cells
-- outside the shape stay dead. A cell is a dot whose size falls with its state, so
-- the wave front is the big dot and the logo reads as a halftone of bands. The
-- color is the state on the closed rainbow ring. No ground.

local F = require("sexy_frame")
local L = require("sexy_logo")
local A = require("sexy_ca")
local HE = require("design_hilbertedge")

local D = {}
D.frame = true
D.inset = HE.inset
D.desc = "Hilbertedge's rainbow margin, with the Cypher Stack logo as a cyclic automaton of rainbow dots near the right edge."
D.pal = {}

function D.draw(C, rng, env)
  HE.draw(C, rng, env)
  local c, NL, k = 0.1, 58, 5
  local mask = L.grid(NL, NL)
  local g = A.cyclic_soup(rng, mask, k)
  for _ = 1, 35 do g = A.cyclic(g, k, 3, 2) end
  local x0, y0 = env.W - 0.9 - NL * c, 6.5
  for j = 1, NL do
    for i = 1, NL do
      local s = g[j][i]
      if s >= 0 then
        local size = c * (0.3 + 0.62 * (1 - s / (k - 1)) ^ 1.3)
        C.frect(x0 + (i - 1) * c + (c - size) / 2, y0 + (j - 1) * c + (c - size) / 2, size, size,
          F.tint(F.ring((s / k + 0.07 * (env.seed - 1)) % 1), 0.95))
      end
    end
  end
  C.text(x0 - 0.3, y0, "CYCLIC 5 STATES", { size = 3.4, col = F.grey, anchor = "se" })
end

return D
