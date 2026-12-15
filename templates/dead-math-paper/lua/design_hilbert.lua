-- design_hilbert: a generalized Hilbert curve (gilbert) filling a rectangle of
-- 18 by 92 cells, one continuous line, colored by its index along a spectral
-- ramp. Neighbors in the plane get close colors, which is the locality the
-- curve is made for. Above it, the true Hilbert curve of order 1 to 4. A
-- legend bar holds the index scale. Spectrum on black.

local ink = require("sexy_ink")
local hex, mix, ramp = ink.hex, ink.mix, ink.ramp
local abs = math.abs

local D = {}
D.desc = "Generalized Hilbert curve over 18 x 92 cells, colored by index, with the orders 1 to 4. Spectrum on black."
D.pal = {
  bg = hex("#050507"), line = hex("#5d6075"), ink = hex("#d7d9e6"),
  spec = { hex("#5b2bd9"), hex("#2f6bff"), hex("#12d4dc"), hex("#4fe27c"), hex("#f4e63c"), hex("#ff9a2e"), hex("#ff3b5c"), hex("#e83fd0"), hex("#5b2bd9") },
}

local function sign(v) return v > 0 and 1 or (v < 0 and -1 or 0) end

-- the gilbert2d recursion, a generalized Hilbert curve for any rectangle, appends the cells to out
local function gilbert(out, x, y, ax, ay, bx, by)
  local w, h = abs(ax + ay), abs(bx + by)
  local dax, day, dbx, dby = sign(ax), sign(ay), sign(bx), sign(by)
  if h == 1 then
    for _ = 1, w do out[#out + 1] = { x, y } x, y = x + dax, y + day end
    return
  end
  if w == 1 then
    for _ = 1, h do out[#out + 1] = { x, y } x, y = x + dbx, y + dby end
    return
  end
  local ax2, ay2, bx2, by2 = ax // 2, ay // 2, bx // 2, by // 2
  local w2, h2 = abs(ax2 + ay2), abs(bx2 + by2)
  if 2 * w > 3 * h then
    if w2 % 2 ~= 0 and w > 2 then ax2, ay2 = ax2 + dax, ay2 + day end
    gilbert(out, x, y, ax2, ay2, bx, by)
    gilbert(out, x + ax2, y + ay2, ax - ax2, ay - ay2, bx, by)
  else
    if h2 % 2 ~= 0 and h > 2 then bx2, by2 = bx2 + dbx, by2 + dby end
    gilbert(out, x, y, bx2, by2, ax2, ay2)
    gilbert(out, x + bx2, y + by2, ax, ay, bx - bx2, by - by2)
    gilbert(out, x + (ax - dax) + (bx2 - dbx), y + (ay - day) + (by2 - dby), -bx2, -by2, -(ax - ax2), -(ay - ay2))
  end
end

-- the d-th cell of the Hilbert curve on an n by n grid, n a power of two
local function d2xy(n, d)
  local x, y, t, s = 0, 0, d, 1
  while s < n do
    local rx = 1 & (t // 2)
    local ry = 1 & (t ~ rx)
    if ry == 0 then
      if rx == 1 then x, y = s - 1 - x, s - 1 - y end
      x, y = y, x
    end
    x, y = x + s * rx, y + s * ry
    t, s = t // 4, s * 2
  end
  return x, y
end

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local cols, rows, pitch = 18, 92, 0.25
  local gx0, gytop = 0.6, H - 3.1
  local cells = {}
  gilbert(cells, 0, 0, cols, 0, 0, rows)
  local n = #cells
  local phase = 0.13 * (env.seed - 1)
  local function col(t) return ramp(P.spec, (t + phase) % 1) end
  local function pos(c) return gx0 + (c[1] + 0.5) * pitch, gytop - (c[2] + 0.5) * pitch end

  -- the curve: a dim wide halo, then the bright core, segment by segment
  C.layer(1)
  for i = 1, n - 1 do
    local x0, y0 = pos(cells[i])
    local x1, y1 = pos(cells[i + 1])
    C.line(x0, y0, x1, y1, mix(P.bg, col((i - 0.5) / (n - 1)), 0.28), 5.6, { cap = 1 })
  end
  C.layer(2)
  for i = 1, n - 1 do
    local x0, y0 = pos(cells[i])
    local x1, y1 = pos(cells[i + 1])
    C.line(x0, y0, x1, y1, col((i - 0.5) / (n - 1)), 3.0, { cap = 1 })
  end

  -- orders 1 to 4 above the curve
  C.layer(3)
  local bx, by, bs = 0.62, H - 2.75, 1.0
  for k = 1, 4 do
    local m, x = 2 ^ k, bx + (k - 1) * 1.22
    local pts = {}
    for d = 0, m * m - 1 do
      local cx, cy = d2xy(m, d)
      pts[#pts + 1] = { x + (cx + 0.5) * bs / m, by + (cy + 0.5) * bs / m }
    end
    C.srect(x - 0.04, by - 0.04, bs + 0.08, bs + 0.08, P.line, 0.4)
    for d = 1, #pts - 1 do
      C.line(pts[d][1], pts[d][2], pts[d + 1][1], pts[d + 1][2], col((d - 0.5) / (#pts - 1)), 0.9 + 0.5 / k, { cap = 1 })
    end
    C.text(x + bs / 2, by - 0.12, string.format("N=%d", k), { size = 3.8, col = P.ink, anchor = "n" })
  end

  -- index legend bar on the right edge
  local ly0, ly1 = gytop - rows * pitch, gytop
  local steps = 60
  for s = 0, steps - 1 do
    local y = ly0 + (ly1 - ly0) * (1 - (s + 1) / steps)
    C.frect(5.3, y, 0.16, (ly1 - ly0) / steps + 0.01, col(s / (steps - 1)))
  end
  for k = 0, 4 do
    local y = ly1 - (ly1 - ly0) * k / 4
    C.line(5.24, y, 5.52, y, P.ink, 0.5)
  end
  C.text(W - 0.3, (ly0 + ly1) / 2, string.format("INDEX 0000 TO %04d", n - 1), { size = 3.8, col = P.ink, anchor = "c", rot = 90 })

  -- plate furniture
  hud.brackets(C, 0.22, 0.45, W - 0.22, H - 0.45, 0.55, P.line, 0.8)
  C.text(0.62, H - 0.62, "HILBERT CURVE", { size = 5.4, col = P.ink, anchor = "nw" })
  C.text(0.62, H - 1.0, "ONE LINE, LOCALITY KEPT", { size = 3.9, col = P.line, anchor = "nw" })
  C.text(0.62, 0.72, string.format("%d X %d = %d CELLS  PHASE %04d", cols, rows, n, env.seed), { size = 3.9, col = P.ink, anchor = "sw" })
  hud.cross(C, 0.5, 1.2, 0.09, P.line, 0.5)
  hud.cross(C, W - 0.5, 1.2, 0.09, P.line, 0.5)
end

return D
