-- design_dendrite: one neuron grown along three edges of the page.
-- The soma sits in the lower-left corner. Its apical dendrite climbs the left
-- margin, turns at the head of the page and runs east as a tuft. Basal
-- dendrites and a thin axon with a terminal arbor follow the foot. Every
-- process is a hairline that tapers and branches. No ground, no panel.

local F = require("sexy_frame")
local hex = require("sexy_ink").hex
local sin, cos, pi, max, min, floor = math.sin, math.cos, math.pi, math.max, math.min, math.floor

local D = {}
D.frame = true
D.inset = 1.4
D.desc = "A single neuron: soma at the lower-left corner, apical dendrite up the left margin and along the head, axon along the foot."
D.pal = { dend = hex("#4a3728"), soma = hex("#b3361f"), axon = hex("#7a5a3a") }

function D.draw(C, rng, env)
  local W, H, P = env.W, env.H, D.pal
  local sx, sy = 1.3, 1.55

  -- the region a process may occupy: the left strip, the head run, the foot run
  local function ok(x, y)
    if x >= 0.4 and x <= 2.6 and y >= 0.55 and y <= H - 0.7 then return true end
    if y >= H - 2.8 and y <= H - 0.7 and x >= 0.55 and x <= 12.5 then return true end
    if y >= 0.55 and y <= 2.0 and x >= 0.55 and x <= W - 0.9 then return true end
    return false
  end

  -- grow one process. o: w0 (pt), taper, wob, trop and tang (steer toward tang(x, y)),
  -- col, maxd (depth of branching), gap (distance between branches), spines
  local grow
  function grow(x, y, ang, len, depth, o)
    local st = 0.07
    local n = max(3, floor(len / st))
    local run, nextb = 0, rng.range(0.5, 1.0) * o.gap
    local px, py = x, y
    for s = 1, n do
      local u = s / n
      local tang = o.tang and o.tang(px, py) or ang
      ang = ang + rng.sym(o.wob) + o.trop * sin(tang - ang)
      local nx, ny, tries = px + st * cos(ang), py + st * sin(ang), 0
      while not ok(nx, ny) and tries < 5 do
        ang = ang + (rng.chance(0.5) and 1 or -1) * rng.range(0.6, 1.4)
        nx, ny = px + st * cos(ang), py + st * sin(ang)
        tries = tries + 1
      end
      if not ok(nx, ny) then return end
      local w = max(0.16, o.w0 * (1 - u) ^ o.taper)
      C.line(px, py, nx, ny, o.col, w, { cap = 1 })
      px, py = nx, ny
      run = run + st
      if depth < o.maxd and run >= nextb and u < 0.92 and u >= (o.from or 0) then
        run, nextb = 0, rng.range(0.6, 1.4) * o.gap
        local side = rng.chance(0.5) and 1 or -1
        local child = {}
        for k, v in pairs(o) do child[k] = v end
        child.w0, child.tang, child.wob = w * 0.7, nil, o.wob * 1.5
        child.trop, child.from = 0, 0
        child.gap = o.gap * 0.8
        grow(px, py, ang + side * rng.range(0.55, 1.05), min(1.4, len * rng.range(0.16, 0.34) + 0.25), depth + 1, child)
      elseif o.spines and w < 0.3 and rng.chance(0.14) then
        local a = ang + (rng.chance(0.5) and 1 or -1) * pi / 2
        C.line(px, py, px + 0.06 * cos(a), py + 0.06 * sin(a), o.col, 0.22)
      end
    end
    if depth >= 2 then C.fcircle(px, py, 0.028, o.col) end
  end

  -- apical dendrite: up the margin, then east along the head
  local function apical(x, y)
    if y < H - 2.55 then return pi / 2 + max(-0.7, min(0.7, 0.9 * (x - 1.3))) end
    return max(-0.6, min(0.6, -0.5 * (y - (H - 1.75))))
  end
  grow(sx, sy + 0.15, pi / 2, 33, 0, { w0 = 1.05, taper = 0.55, wob = 0.035, trop = 0.2, tang = apical,
    col = P.dend, maxd = 2, gap = 2.3, spines = true })

  -- basal dendrites: short, fanning east along the foot
  for _, a in ipairs({ -0.5, -0.1, 0.35 }) do
    grow(sx + 0.1, sy, a, 3.2 + rng.range(0, 1.8), 1, { w0 = 0.7, taper = 0.8, wob = 0.12, trop = 0.05, tang = function() return 0 end,
      col = P.dend, maxd = 2, gap = 1.1, spines = true })
  end

  -- axon: thin, nearly straight along the foot, then a terminal arbor
  grow(sx + 0.1, sy - 0.35, -0.12, 17.0, 0, { w0 = 0.42, taper = 0.2, wob = 0.025, trop = 0.12,
    tang = function(x, y) return 1.2 * (0.95 - y) end, col = P.axon, maxd = 2, gap = 0.9, from = 0.86 })

  -- soma
  C.fcircle(sx, sy, 0.17, P.soma)
  C.scircle(sx, sy, 0.27, P.soma, 0.4)
end

return D
