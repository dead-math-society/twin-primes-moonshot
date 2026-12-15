-- design_neuron: a Golgi-Cox section of cortex. Five pyramidal cells stand down
-- the band, each with a tapered apical trunk, a basal fan, spiny distal
-- branches and a thin axon with collaterals. Out-of-focus cells sit behind.
-- Near-black silhouettes on a golden, vignetted tissue ground, rust accent.

local ink = require("sexy_ink")
local hex, mix = ink.hex, ink.mix
local sin, cos, pi, floor, sqrt, max, min = math.sin, math.cos, math.pi, math.floor, math.sqrt, math.max, math.min

local D = {}
D.desc = "Golgi-stained pyramidal neurons with spiny dendrites and axons on golden tissue. Black and rust on gold."
D.pal = {
  bg = hex("#d99a22"), hi = hex("#f7d27a"), lo = hex("#9b5a0c"), ink = hex("#190d04"),
  mid = hex("#6b3f0e"), rust = hex("#b02a12"),
}

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local xmin, xmax, ymin, ymax = 0.5, W - 0.5, 0.9, H - 0.9

  -- tissue: smooth value noise, a vignette at the edges, a little grain
  C.layer(1)
  local lat = {}
  local function node(i, j)
    local k = i * 4099 + j
    if not lat[k] then lat[k] = rng.u() end
    return lat[k]
  end
  local function nz(x, y)
    local gx, gy = x / 2.4, y / 2.4
    local ix, iy = floor(gx), floor(gy)
    local fx, fy = gx - ix, gy - iy
    fx, fy = fx * fx * (3 - 2 * fx), fy * fy * (3 - 2 * fy)
    local a = node(ix, iy) + (node(ix + 1, iy) - node(ix, iy)) * fx
    local b = node(ix, iy + 1) + (node(ix + 1, iy + 1) - node(ix, iy + 1)) * fx
    return a + (b - a) * fy
  end
  local csx, csy = 0.08, 0.4
  for i = 0, math.ceil(W / csx) - 1 do
    for j = 0, math.ceil(H / csy) - 1 do
      local x, y = (i + 0.5) * csx, (j + 0.5) * csy
      local e = max(0, 1 - min(x, W - x, (y + 4) * 0.5, (H - y + 4) * 0.5) / 1.5)
      local col = mix(P.bg, P.hi, 0.15 + 0.75 * nz(x, y) + rng.sym(0.03))
      col = mix(col, P.lo, e * 0.7)
      C.frect(i * csx, j * csy, csx + 0.012, csy + 0.012, col)
    end
  end

  local function ribbon(pts, w0, w1, col)
    local n = #pts
    local L, R = {}, {}
    for i = 1, n do
      local a, b = pts[max(1, i - 1)], pts[min(n, i + 1)]
      local dx, dy = b[1] - a[1], b[2] - a[2]
      local d = sqrt(dx * dx + dy * dy)
      if d < 1e-9 then d = 1 end
      local w = w0 + (w1 - w0) * (i - 1) / max(1, n - 1)
      L[i] = { pts[i][1] - dy / d * w, pts[i][2] + dx / d * w }
      R[n - i + 1] = { pts[i][1] + dy / d * w, pts[i][2] - dx / d * w }
    end
    for i = 1, n do L[#L + 1] = R[i] end
    C.fpoly(L, col)
  end

  -- one process: a wandering ribbon that forks into two shorter ones.
  -- o: col, wob (angle noise), trop and tang (steer toward angle tang), taper,
  -- spines (depth at or below which spines grow), collat (side branches)
  local grow
  function grow(x, y, ang, len, ws, depth, o)
    local st = 0.07
    local pts = { { x, y } }
    for _ = 1, max(3, floor(len / st)) do
      ang = ang + rng.sym(o.wob) + o.trop * sin(o.tang - ang)
      if x < xmin + 0.35 then ang = ang + 0.3 * sin(0 - ang) elseif x > xmax - 0.35 then ang = ang + 0.3 * sin(pi - ang) end
      x, y = x + st * cos(ang), y + st * sin(ang)
      if y < ymin or y > ymax then break end
      pts[#pts + 1] = { x, y }
    end
    if #pts < 3 then return end
    if o.keep and not o.keep.pts then o.keep.pts = pts end
    local we = max(0.009, ws * o.taper)
    ribbon(pts, ws, we, o.col)
    if o.spines and depth <= o.spines then
      for i = 3, #pts - 1, 2 do
        local p, q = pts[i - 1], pts[i + 1]
        local dx, dy = q[1] - p[1], q[2] - p[2]
        local d = sqrt(dx * dx + dy * dy)
        local s, l = (i % 4 == 1) and 1 or -1, rng.range(0.04, 0.09)
        C.moveto(pts[i][1], pts[i][2])
        C.lineto(pts[i][1] - s * dy / d * l, pts[i][2] + s * dx / d * l)
      end
      C.stroke(o.col, 0.45)
    end
    if o.collat and #pts > 8 then
      local o2 = setmetatable({ collat = false, spines = o.spines }, { __index = o })
      for _ = 1, o.collat do
        local i = rng.int(floor(#pts * 0.3), #pts - 2)
        local a = math.atan(pts[i + 1][2] - pts[i][2], pts[i + 1][1] - pts[i][1])
        grow(pts[i][1], pts[i][2], a + (rng.chance(0.5) and 1 or -1) * rng.range(0.9, 1.3), len * 0.45, ws * 0.7, max(0, depth - 1), o2)
      end
    end
    if depth > 0 then
      for s = -1, 1, 2 do
        grow(x, y, ang + s * rng.range(0.3, 0.8), len * rng.range(0.62, 0.86), we * 0.95, depth - 1, o)
      end
    end
    return x, y
  end

  -- the cell: apical trunk, basal fan, axon. k scales the arbor.
  local function cell(cx, cy, col, k, detail, keep)
    local dend = { col = col, wob = 0.22, trop = 0.0, tang = pi / 2, taper = 0.74, spines = detail and 1 or nil }
    local apical = setmetatable({ trop = 0.09, wob = 0.14, taper = 0.8, collat = detail and 3 or nil, keep = keep and keep.apical }, { __index = dend })
    grow(cx, cy + 0.15 * k, pi / 2 + rng.sym(0.25), 2.7 * k, 0.05 * k, 3, apical)
    for j = 0, 4 do
      local a = pi * (1.14 + 0.72 * j / 4) + rng.sym(0.12)
      grow(cx + 0.14 * k * cos(a), cy + 0.14 * k * sin(a), a, rng.range(0.85, 1.25) * k, 0.032 * k, 2, dend)
    end
    local ax = { col = col, wob = 0.1, trop = 0.12, tang = -pi / 2, taper = 0.9, collat = detail and 3 or nil, keep = keep and keep.axon }
    local ex, ey = grow(cx, cy - 0.16 * k, -pi / 2 + rng.sym(0.3), 3.9 * k, 0.014 * k, 0, ax)
    if detail and ex then C.fcircle(ex, ey, 0.04, col) end
    -- soma: a rounded pyramid, point up
    local pts = {}
    for t = 0, 11 do
      local a = t * pi / 6
      local rx, ry = 0.2 * k, 0.21 * k
      if t == 3 then ry = ry + 0.15 * k elseif t == 2 or t == 4 then ry = ry + 0.04 * k end
      pts[#pts + 1] = { cx + rx * cos(a) * (1 + rng.sym(0.06)), cy + ry * sin(a) * (1 + rng.sym(0.06)) }
    end
    C.smooth(pts, true) C.fill(col)
    if detail then C.scircle(cx, cy, 0.3, mix(P.bg, P.mid, 0.6), 0.4) end
  end

  -- cells out of the focal plane
  C.layer(2)
  local ghost = mix(P.bg, P.mid, 0.55)
  for _, g in ipairs({ { 4.4, 22.0 }, { 1.4, 17.0 }, { 4.5, 12.0 }, { 1.5, 7.0 }, { 4.2, 2.6 } }) do
    cell(g[1], g[2], ghost, 1.15, false)
  end

  C.layer(3)
  local cells = { { 2.3, 24.3 }, { 3.7, 19.4 }, { 2.2, 14.3 }, { 3.6, 9.5 }, { 2.4, 4.7 } }
  local keep = { apical = {}, axon = {} }
  for k, c in ipairs(cells) do cell(c[1], c[2], P.ink, 1, true, k == 2 and keep or nil) end

  -- plate furniture
  C.layer(4)
  hud.brackets(C, 0.22, 0.45, W - 0.22, H - 0.45, 0.5, P.ink, 0.8)
  local fill = mix(P.bg, P.hi, 0.55)
  local function tag(tx, ty, lx, ly, str, anchor)
    C.scircle(tx, ty, 0.1, P.rust, 0.7)
    C.line(tx + (lx > tx and 0.07 or -0.07), ty, lx, ly, P.rust, 0.6)
    C.text(lx, ly, str, { size = 4.4, col = P.ink, anchor = anchor, fill = fill })
  end
  local s2 = cells[2]
  tag(s2[1], s2[2], W - 0.62, s2[2] + 0.55, "SOMA", "se")
  local ap, axp = keep.apical.pts, keep.axon.pts
  local pa, pb = ap[floor(#ap * 0.5)], axp[floor(#axp * 0.6)]
  tag(pa[1], pa[2], 0.62, pa[2] + 0.6, "APICAL TRUNK", "sw")
  tag(pb[1], pb[2], 0.62, pb[2] - 0.6, "AXON", "nw")
  local s4 = cells[4]
  tag(s4[1] + 0.8, s4[2] - 0.9, W - 0.62, s4[2] - 1.6, "SPINES", "ne")
  C.text(0.5, H - 0.8, "GOLGI-COX  X400", { size = 5, col = P.ink, anchor = "nw", fill = fill })
  C.text(0.5, H - 1.15, "NEOCORTEX  LAYER V", { size = 4.2, col = P.mid, anchor = "nw", fill = fill })
  C.text(0.5, 0.78, string.format("SECTION %04d", env.seed), { size = 4.2, col = P.ink, anchor = "sw", fill = fill })
  -- scale bar, 1 cm is 100 um
  C.line(W - 2.0, 1.25, W - 1.0, 1.25, P.ink, 1.1)
  C.line(W - 2.0, 1.15, W - 2.0, 1.35, P.ink, 0.8) C.line(W - 1.0, 1.15, W - 1.0, 1.35, P.ink, 0.8)
  C.text(W - 1.5, 1.4, "100 UM", { size = 4.2, col = P.ink, anchor = "s", fill = fill })
  -- an action potential
  local tr, bx, by = {}, 1.0, 1.9
  for i = 0, 40 do
    local t = i / 40
    local v = (t < 0.3) and 0 or (t < 0.4 and (t - 0.3) / 0.1 * 1.0) or (t < 0.52 and (1 - (t - 0.4) / 0.12) * 1.0 - (t - 0.4) / 0.12 * 0.3)
      or (t < 0.8 and -0.3 * (1 - (t - 0.52) / 0.28)) or 0
    tr[#tr + 1] = { bx + t * 1.5, by + v * 0.7 }
  end
  C.spoly(tr, P.rust, 0.9, false, { join = 1 })
  C.text(bx, by + 0.78, "+40 MV", { size = 3.8, col = P.rust, anchor = "sw", fill = fill })
  C.frect(W - 0.07, 0, 0.07, H, P.ink)
end

return D
