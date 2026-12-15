-- design_horizon: elementary cellular automata standing on two page edges.
-- Rule 90 grows rows of small Sierpinski pyramids up from the bottom edge,
-- rule 30 grows a short chaotic fringe up the left edge from the corner. Both
-- thin out with distance from the edge and the corner until the paper is white
-- again, so the automata read as the page's own texture. No ground.

local F = require("sexy_frame")
local hex = require("sexy_ink").hex

local D = {}
D.frame = true
D.inset = 1.2
D.desc = "Rule 90 pyramids on the bottom edge, rule 30 on the left edge, dissolving with distance from the corner."
D.pal = { r90 = hex("#27358f"), r30 = hex("#d4481c") }

-- rows of an elementary cellular automaton, ring boundary, row 1 is the seed
local function evolve(rule, n, rows, seed)
  local g = { seed }
  for r = 2, rows do
    local prev, row = g[r - 1], {}
    for i = 1, n do
      local l, c, rt = prev[(i - 2) % n + 1], prev[i], prev[i % n + 1]
      row[i] = (rule >> (l * 4 + c * 2 + rt)) & 1
    end
    g[r] = row
  end
  return g
end

local function seeds(rng, n, count, jitter)
  local s = {}
  for i = 1, n do s[i] = 0 end
  for k = 1, count do
    local i = math.floor((k - 0.5) / count * n + rng.sym(jitter)) % n + 1
    s[i] = 1
  end
  return s
end

function D.draw(C, rng, env)
  local W, H, P = env.W, env.H, D.pal
  local c = 0.1                              -- cell pitch, cm
  local live = 0.8                           -- the filled part of a cell

  -- bottom edge: rule 90, seed row at the top of the strip, base on the page edge
  local n, R = math.floor(W / c), 20
  local g = evolve(90, n, R, seeds(rng, n, 5, 6))
  for r = 1, R do
    local dist = R - r                       -- rows above the page edge
    for i = 1, n do
      if g[r][i] == 1 then
        local x = (i - 1) * c
        local keep = math.min(1, 1.6 * (1 - dist / R) ^ 0.7) * (0.75 + 0.25 * math.exp(-x / (0.7 * W)))
        if rng.chance(keep) then
          C.frect(x, dist * c, c * live, c * live, F.tint(P.r90, 0.4 + 0.6 * (1 - dist / R) ^ 0.7))
        end
      end
    end
  end

  -- left edge: rule 30, seed column at the inner side of the strip, base on the page edge
  local ny, Rl = math.floor(H / c), 9
  local g2 = evolve(30, ny, Rl, seeds(rng, ny, 40, 3))
  for j = 1, Rl do
    local dist = Rl - j
    for i = 1, ny do
      if g2[j][i] == 1 then
        local y = (i - 1) * c
        local keep = math.min(1, 1.5 * (1 - dist / Rl) ^ 0.7) * math.exp(-y / (0.16 * H))
        if rng.chance(keep) then
          C.frect(dist * c, y, c * live, c * live, F.tint(P.r30, 0.45 + 0.55 * (1 - dist / Rl)))
        end
      end
    end
  end

  C.text(W - 0.7, 2.2, string.format("RULE 90  %d CELLS", n), { size = 3.4, col = F.grey, anchor = "se" })
  C.text(1.3, 6.2, "RULE 30", { size = 3.4, col = F.grey, anchor = "c", rot = 90 })
end

return D
