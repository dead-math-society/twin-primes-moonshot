-- design_ridge: horizon's pyramids, with the Cypher Stack logo rising from the foot.
-- Rule 90 pyramids stand on the bottom edge, as in horizon, and the left edge is
-- left bare. At the lower right one more rule 90 automaton runs down through the
-- shape of the logo, dead outside it, and ends in the foot, so the pyramids at the
-- right of the page are its continuation. The chevron and the diamond meet the
-- lattice at 45 degrees, the speed of light of the rule. No ground.

local F = require("sexy_frame")
local L = require("sexy_logo")
local A = require("sexy_ca")
local HZ = require("sexy_horizon")

local D = {}
D.frame = true
D.inset = 1.2
D.desc = "Horizon's rule 90 foot with the Cypher Stack logo grown from it at the lower right, rule 90 inside the logo shape."
D.pal = HZ.pal

function D.draw(C, rng, env)
  local W, P = env.W, D.pal
  local c, R, NL = HZ.c, HZ.R, 52
  local n = math.floor(W / c)
  local mask = L.grid(NL, NL)
  local i0 = n - NL - 6                       -- the logo's column offset
  local T = NL + R

  local function inmask(r, i)                 -- r <= NL: a cell of the logo rows
    local lx = i - i0
    return lx >= 1 and lx <= NL and mask[NL - r + 1][lx]
  end
  local function nucleate(r, row)
    if r > NL then return end
    for i = i0 + 1, i0 + NL do
      if inmask(r, i) then
        if r == 1 or not (inmask(r - 1, i) or inmask(r - 1, i - 1) or inmask(r - 1, i + 1)) then
          row[i] = 1
        elseif rng.chance(0.07) then
          row[i] = 1 - row[i]
        end
      end
    end
  end

  local first = {}
  for i = 1, n do first[i] = 0 end
  nucleate(1, first)
  local g = A.evolve(90, n, T, first, {
    gate = function(i, r) return r > NL or inmask(r, i) end,
    inject = function(r, row)
      nucleate(r, row)
      if r == NL + 1 then                     -- horizon's five pyramids join at the top of the foot
        local s = HZ.foot_seeds(rng, n)
        for i = 1, n do if s[i] == 1 then row[i] = row[i] ~ 1 end end
      end
    end })

  HZ.draw_foot(C, rng, g, NL, n, W, P.r90)
  for r = 1, NL do
    for i = i0 + 1, i0 + NL do
      if g[r][i] == 1 then
        C.frect((i - 1) * c, (R + NL - r) * c, c * HZ.live, c * HZ.live, F.tint(P.r90, 1))
      end
    end
  end

  C.text(i0 * c - 0.4, 2.3, string.format("RULE 90  %d CELLS", n), { size = 3.4, col = F.grey, anchor = "se" })
end

return D
