-- design_hilbertedge: one rainbow Hilbert line down the left margin of the page.
-- A generalized Hilbert curve (gilbert) fills a strip 11 cells wide and 160 tall,
-- one continuous hairline colored by its index. It starts at the top, runs down
-- the left half and comes back up the right half, so red and violet meet at
-- the head. The line fades into the paper toward the head and the foot, so it
-- ends as the page's own white and never as the edge of a panel. No ground.

local F = require("sexy_frame")
local HB = require("sexy_hilbert")

local D = {}
D.frame = true
D.inset = 1.4          -- cm: the left edge motif is 14 mm deep, the cover text starts 16 mm beyond
D.desc = "One rainbow Hilbert hairline, 11 by 160 cells, down the left margin, dissolving into the paper at both ends."
D.pal = {}

function D.draw(C, rng, env)
  local cols, rows, pitch = 11, 160, 0.14
  local x0, ytop = 0.72, env.H - 2.6
  local cells = {}
  HB.gilbert(cells, 0, 0, cols, 0, 0, rows)
  local n = #cells
  local phase = 0.07 * (env.seed - 1)
  local function pos(c) return x0 + (c[1] + 0.5) * pitch, ytop - (c[2] + 0.5) * pitch end
  -- ends dissolve: full color between 8 and 92 percent of the strip's height
  local function weight(y)
    local v = (ytop - y) / (rows * pitch)
    return 0.05 + 0.95 * math.min(F.step(0, 0.08, v), F.step(0, 0.08, 1 - v))
  end

  for i = 1, n - 1 do
    local t = (i - 0.5) / (n - 1)
    local xa, ya = pos(cells[i])
    local xb, yb = pos(cells[i + 1])
    C.line(xa, ya, xb, yb, F.tint(F.rainbow((t + phase) % 1), weight((ya + yb) / 2)), 0.7, { cap = 1 })
  end

  -- two registration marks and a caption keep the schematic feel
  env.hud.cross(C, x0 + cols * pitch / 2, ytop + 0.42, 0.09, F.pale, 0.5)
  env.hud.cross(C, x0 + cols * pitch / 2, ytop - rows * pitch - 0.42, 0.09, F.pale, 0.5)
  C.text(0.4, ytop - rows * pitch / 2, string.format("HILBERT %d X %d = %d CELLS", cols, rows, n),
    { size = 3.4, col = F.grey, anchor = "c", rot = 90 })
end

return D
