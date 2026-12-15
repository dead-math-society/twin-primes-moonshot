-- design_hilbertframe: one rainbow, cut into four corner pieces and a hairline.
-- A hairline border runs round the page, its color the spectrum along the
-- perimeter. At each corner the border steps aside for a small order-3
-- Hilbert curve whose colors continue the border's hue: the four glyphs tile
-- the spectrum, each owning one quarter. No ground is painted.

local F = require("sexy_frame")
local HB = require("sexy_hilbert")

local D = {}
D.frame = true
D.inset = 0.6          -- 6 mm: with the cover's 16 mm the text starts 22 mm in, as at the right
D.desc = "Hairline page border in a closed spectrum, four order-3 Hilbert corner glyphs carrying one quarter of the spectrum each."
D.pal = {}

function D.draw(C, rng, env)
  local W, H = env.W, env.H
  local b, g = 0.6, 1.5                      -- border inset, glyph side
  local gap = 0.16
  local x0, y0, x1, y1 = b, b, W - b, H - b
  local perim = 2 * ((x1 - x0) + (y1 - y0))
  local phase = 0.05 * (env.seed - 1)
  -- clockwise from the top-left corner: top, right, bottom, left
  local function ring(s) return F.ring(s + phase) end
  local topl = { x0, y1 }
  local function at(s)                        -- s in [0, perim): point and direction
    local w, h = x1 - x0, y1 - y0
    if s < w then return x0 + s, y1 end
    s = s - w
    if s < h then return x1, y1 - s end
    s = s - h
    if s < w then return x1 - s, y0 end
    return x0, y0 + (s - w)
  end
  -- stretches of the border not covered by a glyph: along each edge, from one glyph to the next
  local w, h = x1 - x0, y1 - y0
  local edges = {
    { 0, w },                                  -- top
    { w, w + h },                              -- right
    { w + h, 2 * w + h },                      -- bottom
    { 2 * w + h, perim },                      -- left
  }
  local step = 0.12
  for _, e in ipairs(edges) do
    local a, z = e[1] + g + gap, e[2] - g - gap
    local s = a
    while s < z do
      local s2 = math.min(z, s + step)
      local xa, ya = at(s)
      local xb, yb = at(s2)
      C.line(xa, ya, xb, yb, ring((s + s2) / 2 / perim), 0.6, { cap = 0 })
      s = s2
    end
  end

  -- corner glyphs: the Hilbert curve of order 3, mirrored per corner
  local corners = {
    { x0, y1 - g, 0,  1, 1 },                  -- top-left: x0, y0 of the glyph square, and the mirror signs
    { x1 - g, y1 - g, 0.216, -1, 1 },
    { x1 - g, y0, 0.5, -1, -1 },
    { x0, y0, 0.716, 1, -1 },
  }
  local n, order = 8, 3
  local pts = {}
  for d = 0, n * n - 1 do pts[#pts + 1] = { HB.d2xy(n, d) } end
  for k, c in ipairs(corners) do
    local gx, gy, s0, mx, my = c[1], c[2], c[3], c[4], c[5]
    -- the glyph owns a quarter of the ring, centered on its corner
    local lo = s0 - 0.125
    for d = 1, #pts - 1 do
      local function p(q)
        local u, v = (q[1] + 0.5) / n, (q[2] + 0.5) / n
        if mx < 0 then u = 1 - u end
        if my < 0 then v = 1 - v end
        return gx + u * g, gy + v * g
      end
      local xa, ya = p(pts[d])
      local xb, yb = p(pts[d + 1])
      local t = (d - 0.5) / (#pts - 1)
      C.line(xa, ya, xb, yb, ring(lo + 0.25 * t), 0.8, { cap = 1, join = 1 })
    end
  end

  -- a tick at the middle of each edge, and a caption over the bottom rule
  local mid = { { W / 2, y1, 0, -1 }, { x1, H / 2, -1, 0 }, { W / 2, y0, 0, 1 }, { x0, H / 2, 1, 0 } }
  for _, m in ipairs(mid) do
    C.line(m[1], m[2], m[1] + m[3] * 0.28, m[2] + m[4] * 0.28, F.grey, 0.5)
  end
  C.text(W / 2, y0, "HILBERT N=3  4 X 64 CELLS", { size = 3.4, col = F.grey, anchor = "c", fill = F.paper })
end

return D
