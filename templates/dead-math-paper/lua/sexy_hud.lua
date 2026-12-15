-- sexy_hud.lua: instrument-panel furniture shared by the designs.
-- Brackets, rulers, crosshairs, callout leaders, graticules, dials.
-- All take a canvas C from sexy_ink and work in cm.

local H = {}
local sin, cos, pi, floor, abs, max, min = math.sin, math.cos, math.pi, math.floor, math.abs, math.max, math.min

-- corner brackets around a rectangle, arm length a
function H.brackets(C, x0, y0, x1, y1, a, col, lw)
  C.moveto(x0, y0 + a) C.lineto(x0, y0) C.lineto(x0 + a, y0)
  C.moveto(x1 - a, y0) C.lineto(x1, y0) C.lineto(x1, y0 + a)
  C.moveto(x1, y1 - a) C.lineto(x1, y1) C.lineto(x1 - a, y1)
  C.moveto(x0 + a, y1) C.lineto(x0, y1) C.lineto(x0, y1 - a)
  C.stroke(col, lw, { join = 0, cap = 0 })
end

-- a plus-shaped registration mark
function H.cross(C, x, y, s, col, lw)
  C.moveto(x - s, y) C.lineto(x + s, y)
  C.moveto(x, y - s) C.lineto(x, y + s)
  C.stroke(col, lw)
end

-- crosshair with a gap at the center and a small ring
function H.reticle(C, x, y, s, gap, col, lw)
  C.moveto(x - s, y) C.lineto(x - gap, y) C.moveto(x + gap, y) C.lineto(x + s, y)
  C.moveto(x, y - s) C.lineto(x, y - gap) C.moveto(x, y + gap) C.lineto(x, y + s)
  C.stroke(col, lw)
  C.scircle(x, y, gap * 0.55, col, lw)
end

-- vertical ruler at x from y0 to y1. Ticks every `step` cm, every `every`th
-- is long. dir = -1 puts ticks to the left of x, +1 to the right.
function H.ruler(C, x, y0, y1, step, every, short, long, col, lw, dir)
  dir = dir or 1
  local n = floor((y1 - y0) / step + 1e-6)
  for i = 0, n do
    local y = y0 + i * step
    local len = (i % every == 0) and long or short
    C.moveto(x, y) C.lineto(x + dir * len, y)
  end
  C.moveto(x, y0) C.lineto(x, y1)
  C.stroke(col, lw)
end

-- horizontal graticule: minor lines every `step`, major every `every` lines
function H.grid(C, x0, y0, x1, y1, step, every, minorcol, majorcol, lw)
  local nx, ny = floor((x1 - x0) / step + 1e-6), floor((y1 - y0) / step + 1e-6)
  for i = 0, nx do
    if i % every ~= 0 then C.moveto(x0 + i * step, y0) C.lineto(x0 + i * step, y1) end
  end
  for j = 0, ny do
    if j % every ~= 0 then C.moveto(x0, y0 + j * step) C.lineto(x1, y0 + j * step) end
  end
  C.stroke(minorcol, lw)
  for i = 0, nx do
    if i % every == 0 then C.moveto(x0 + i * step, y0) C.lineto(x0 + i * step, y1) end
  end
  for j = 0, ny do
    if j % every == 0 then C.moveto(x0, y0 + j * step) C.lineto(x1, y0 + j * step) end
  end
  C.stroke(majorcol, lw * 1.6)
end

-- Callout: a ring at the target (tx, ty), a leader at 45 degrees to the
-- height of the label, then a horizontal run to (lx, ly). The label sits
-- above the run, starting at the near end. side = "w" when the label lies to
-- the left of the target, "e" to the right.
function H.callout(C, tx, ty, lx, ly, text, col, o)
  o = o or {}
  local lw = o.lw or 0.5
  local dir = (lx >= tx) and 1 or -1
  local d = abs(ly - ty)
  local ex = tx + dir * min(d, abs(lx - tx))
  if o.ring ~= false then C.scircle(tx, ty, o.r or 0.07, col, lw) end
  C.moveto(tx + dir * (o.r or 0.07) * 0.7, ty + ((ly >= ty) and 1 or -1) * (o.r or 0.07) * 0.7)
  C.lineto(ex, ly) C.lineto(lx, ly)
  C.stroke(col, lw)
  C.fcircle(lx, ly, 0.03, col)
  if text then
    C.text(dir > 0 and lx or lx, ly + 0.07, text, { size = o.size or 4.6, col = o.tcol or col,
      anchor = dir > 0 and "sw" or "se" })
  end
end

-- dial: concentric arcs with gaps and ticks, a decorative instrument ring
function H.dial(C, cx, cy, r, col, lw, rng)
  for k = 1, 3 do
    local rr = r * (1 - (k - 1) * 0.16)
    local a = rng.range(0, 360)
    local nseg = 2 + k
    for s = 0, nseg - 1 do
      local a0 = a + s * 360 / nseg + rng.range(4, 14)
      local a1 = a + (s + 1) * 360 / nseg - rng.range(4, 14)
      C.arc(cx, cy, rr, a0, a1)
      C.stroke(col, lw * (k == 1 and 1.4 or 1))
    end
  end
  for i = 0, 71 do
    local a = i * 5 * pi / 180
    local l = (i % 6 == 0) and 0.12 or 0.06
    C.moveto(cx + (r * 1.07) * cos(a), cy + (r * 1.07) * sin(a))
    C.lineto(cx + (r * 1.07 + l) * cos(a), cy + (r * 1.07 + l) * sin(a))
  end
  C.stroke(col, lw * 0.7)
end

return H
