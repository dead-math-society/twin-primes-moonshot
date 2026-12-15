-- design_circuit: a two-layer circuit board. Components are placed by
-- rejection sampling, nets are buses and pull-ups, and every net is routed by
-- A* over an eight-direction grid with a via move between the layers.
-- Pale gold traces on deep green soldermask, silkscreen in ivory.

local ink = require("sexy_ink")
local hex, mix = ink.hex, ink.mix

local D = {}
D.desc = "Two-layer circuit board: QFP, SOIC and header footprints, buses routed by A* at 45 degrees, vias and silkscreen. Pale gold on deep green."
D.pal = {
  bg = hex("#06201a"), body = hex("#0c2d26"), top = hex("#d9b45b"), bot = hex("#3f9a8c"),
  silk = hex("#d8d9c4"), dimsilk = hex("#7c9a8c"), edge = hex("#8a6f2e"),
}

local floor, abs, max, min, sqrt = math.floor, math.abs, math.max, math.min, math.sqrt

-- binary min-heap on parallel arrays
local function heap()
  local k, v, n = {}, {}, 0
  local h = {}
  function h.push(key, val)
    n = n + 1
    local i = n
    while i > 1 do
      local p = i // 2
      if k[p] <= key then break end
      k[i], v[i] = k[p], v[p]
      i = p
    end
    k[i], v[i] = key, val
  end
  function h.pop()
    local rk, rv = k[1], v[1]
    local key, val = k[n], v[n]
    k[n], v[n] = nil, nil
    n = n - 1
    if n > 0 then
      local i = 1
      while true do
        local c = i * 2
        if c > n then break end
        if c < n and k[c + 1] < k[c] then c = c + 1 end
        if k[c] >= key then break end
        k[i], v[i] = k[c], v[c]
        i = c
      end
      k[i], v[i] = key, val
    end
    return rv, rk
  end
  function h.empty() return n == 0 end
  return h
end

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local g = 0.1
  local bx0, by0 = 0.5, 0.95
  local nx, ny = floor((W - 2 * bx0) / g), floor((H - 2 * by0) / g)
  local function X(ix) return bx0 + ix * g end
  local function Y(iy) return by0 + iy * g end

  -- occupancy: nil free, positive net id, negative pad id
  local occ = {}
  local function key(l, ix, iy) return (l * nx + ix) * ny + iy end
  local function inside(ix, iy) return ix >= 1 and ix <= nx - 2 and iy >= 1 and iy <= ny - 2 end
  local function block(ix, iy, id, both)
    for l = 0, 1 do
      local kk = key(l, ix, iy)
      if occ[kk] == nil then occ[kk] = id end
    end
  end
  local function blockbox(x0, y0, x1, y1, id)
    for ix = x0, x1 do for iy = y0, y1 do block(ix, iy, id) end end
  end

  -- ---------------------------------------------------------- components
  local comps, pins = {}, {}
  local function addpin(c, ix, iy, row)
    pins[#pins + 1] = { ix = ix, iy = iy, c = c, row = row, net = nil }
    return #pins
  end
  local boxes = {}
  local function free(x0, y0, x1, y1)
    if x0 < 1 or y0 < 1 or x1 > nx - 2 or y1 > ny - 2 then return false end
    for _, b in ipairs(boxes) do
      if not (x1 + 3 < b[1] or x0 - 3 > b[3] or y1 + 3 < b[2] or y0 - 3 > b[4]) then return false end
    end
    return true
  end
  local function place(w, h)
    for _ = 1, 400 do
      local x0, y0 = rng.int(1, nx - w - 2), rng.int(1, ny - h - 2)
      if free(x0, y0, x0 + w, y0 + h) then
        boxes[#boxes + 1] = { x0, y0, x0 + w, y0 + h }
        return x0, y0
      end
    end
  end
  local refn = { U = 0, J = 0, R = 0, C = 0 }
  local function ref(p) refn[p] = refn[p] + 1 return p .. refn[p] end

  local function qfp(body, per)
    local pad = 3
    local w = body + 2 * pad
    local x0, y0 = place(w, w)
    if not x0 then return end
    local c = { kind = "qfp", x0 = x0, y0 = y0, w = w, h = w, bx = x0 + pad, by = y0 + pad, body = body, ref = ref("U"), pads = {} }
    comps[#comps + 1] = c
    local step = 3
    local off = (body - step * (per - 1)) // 2
    local rows = { S = {}, N = {}, W = {}, E = {} }
    for k = 0, per - 1 do
      local t = off + k * step
      rows.S[k + 1] = addpin(c, c.bx + t, y0, "S")
      rows.N[k + 1] = addpin(c, c.bx + t, y0 + w, "N")
      rows.W[k + 1] = addpin(c, x0, c.by + t, "W")
      rows.E[k + 1] = addpin(c, x0 + w, c.by + t, "E")
    end
    c.rows = rows
    blockbox(x0, y0, x0 + w, y0 + w, -1000 - #comps)
    return c
  end
  local function soic(per)
    local bw, bh = 8, per * 2 + 2
    local pad = 3
    local w, h = bw + 2 * pad, bh
    local x0, y0 = place(w, h)
    if not x0 then return end
    local c = { kind = "soic", x0 = x0, y0 = y0, w = w, h = h, bx = x0 + pad, by = y0, body = bw, bh = bh, ref = ref("U") }
    comps[#comps + 1] = c
    local rows = { W = {}, E = {} }
    for k = 0, per - 1 do
      rows.W[k + 1] = addpin(c, x0, y0 + 2 + k * 2, "W")
      rows.E[k + 1] = addpin(c, x0 + w, y0 + 2 + k * 2, "E")
    end
    c.rows = rows
    blockbox(x0, y0, x0 + w, y0 + h, -1000 - #comps)
    return c
  end
  local function header(per)
    local w, h = 5, per * 3
    local x0, y0 = place(w, h)
    if not x0 then return end
    local c = { kind = "hdr", x0 = x0, y0 = y0, w = w, h = h, ref = ref("J") }
    comps[#comps + 1] = c
    local rows = { W = {}, E = {} }
    for k = 0, per - 1 do
      rows.W[k + 1] = addpin(c, x0 + 1, y0 + 1 + k * 3, "W")
      rows.E[k + 1] = addpin(c, x0 + 4, y0 + 1 + k * 3, "E")
    end
    c.rows = rows
    blockbox(x0, y0, x0 + w, y0 + h, -1000 - #comps)
    return c
  end
  local function passive(vert)
    local w, h = vert and 3 or 7, vert and 7 or 3
    local x0, y0 = place(w, h)
    if not x0 then return end
    local p = (vert and "C" or "R")
    if rng.chance(0.4) then p = "C" else p = "R" end
    local c = { kind = "pas", x0 = x0, y0 = y0, w = w, h = h, vert = vert, ref = ref(p) }
    comps[#comps + 1] = c
    if vert then
      c.a = addpin(c, x0 + 1, y0 + 1, "S")
      c.b = addpin(c, x0 + 1, y0 + 5, "N")
    else
      c.a = addpin(c, x0 + 1, y0 + 1, "W")
      c.b = addpin(c, x0 + 5, y0 + 1, "E")
    end
    blockbox(x0, y0, x0 + w, y0 + h, -1000 - #comps)
    return c
  end

  qfp(16, 5) qfp(16, 5)
  qfp(12, 4) qfp(12, 4) qfp(12, 4)
  for _ = 1, 4 do soic(5) end
  for _ = 1, 3 do header(6) end
  for _ = 1, 26 do passive(rng.chance(0.5)) end
  -- reserve mounting holes
  local holes = { { 0.62, 1.07 }, { W - 0.62, 1.07 }, { 0.62, H - 1.07 }, { W - 0.62, H - 1.07 } }

  -- pad cells and their clearance: pins block until their net owns them
  for pid, p in ipairs(pins) do
    for dx = -1, 1 do for dy = -1, 1 do
      if inside(p.ix + dx, p.iy + dy) then
        for l = 0, 1 do
          local kk = key(l, p.ix + dx, p.iy + dy)
          if occ[kk] == nil or occ[kk] <= -1000 then occ[kk] = -pid end
        end
      end
    end end
  end
  -- component bodies stay blocked, but the clearance that the pad loop took
  -- from a body stays the pad's

  -- ---------------------------------------------------------- nets
  local nets = {}
  local function used(pid) return pins[pid].net ~= nil end
  local function dist(a, b)
    return abs(pins[a].ix - pins[b].ix) + abs(pins[a].iy - pins[b].iy)
  end
  local function connect(a, b)
    if a == b or used(a) or used(b) or pins[a].c == pins[b].c then return end
    nets[#nets + 1] = { a = a, b = b }
    pins[a].net, pins[b].net = #nets, #nets
  end
  -- buses between pin rows of two components
  local rowcomps = {}
  for _, c in ipairs(comps) do if c.rows then rowcomps[#rowcomps + 1] = c end end
  for _ = 1, 12 do
    local A, B = rng.pick(rowcomps), rng.pick(rowcomps)
    if A ~= B then
      local sidesA, sidesB = {}, {}
      for s in pairs(A.rows) do sidesA[#sidesA + 1] = s end
      for s in pairs(B.rows) do sidesB[#sidesB + 1] = s end
      table.sort(sidesA) table.sort(sidesB)
      local ra, rb = A.rows[rng.pick(sidesA)], B.rows[rng.pick(sidesB)]
      local m = min(#ra, #rb, rng.int(3, 6))
      local sa, sb = rng.int(1, #ra - m + 1), rng.int(1, #rb - m + 1)
      local d1, d2 = 0, 0
      for k = 0, m - 1 do d1 = d1 + dist(ra[sa + k], rb[sb + k]) d2 = d2 + dist(ra[sa + k], rb[sb + m - 1 - k]) end
      for k = 0, m - 1 do
        if d1 <= d2 then connect(ra[sa + k], rb[sb + k]) else connect(ra[sa + k], rb[sb + m - 1 - k]) end
      end
    end
  end
  -- passives: one pad to a nearby free IC pin, the other to a nearby passive pad
  for _, c in ipairs(comps) do
    if c.kind == "pas" then
      local best, bd = nil, 1e9
      for pid, p in ipairs(pins) do
        if not used(pid) and p.c ~= c and p.c.kind ~= "pas" then
          local d = dist(c.a, pid) + rng.range(0, 12)
          if d < bd then best, bd = pid, d end
        end
      end
      if best then connect(c.a, best) end
      best, bd = nil, 1e9
      for pid, p in ipairs(pins) do
        if not used(pid) and p.c ~= c and p.c.kind == "pas" then
          local d = dist(c.b, pid) + rng.range(0, 10)
          if d < bd then best, bd = pid, d end
        end
      end
      if best and bd < 60 then connect(c.b, best) end
    end
  end
  -- more nets: every free IC pin to its nearest free pin of another part
  local order = {}
  for pid, p in ipairs(pins) do if p.c.kind ~= "pas" then order[#order + 1] = pid end end
  for i = #order, 2, -1 do local j = rng.int(1, i) order[i], order[j] = order[j], order[i] end
  for _, pid in ipairs(order) do
    if not used(pid) and rng.chance(0.8) then
      local best, bd = nil, 1e9
      for q, p in ipairs(pins) do
        if not used(q) and p.c ~= pins[pid].c and p.c.kind ~= "pas" then
          local d = dist(pid, q) + rng.range(0, 8)
          if d < bd then best, bd = q, d end
        end
      end
      if best and bd < 90 then connect(pid, best) end
    end
  end
  table.sort(nets, function(a, b) return dist(a.a, a.b) < dist(b.a, b.b) end)
  for i, n in ipairs(nets) do pins[n.a].net, pins[n.b].net = i, i end

  -- ---------------------------------------------------------- routing
  local DIRS = { { 1, 0, 1 }, { -1, 0, 1 }, { 0, 1, 1 }, { 0, -1, 1 },
    { 1, 1, 1.414 }, { 1, -1, 1.414 }, { -1, 1, 1.414 }, { -1, -1, 1.414 } }
  local VIA, TURN = 7, 0.6

  local function route(net, nid)
    local pa, pb = pins[net.a], pins[net.b]
    local ok = { [-net.a] = true, [-net.b] = true, [nid] = true }
    local function allowed(l, ix, iy)
      if not inside(ix, iy) then return false end
      local v = occ[key(l, ix, iy)]
      return v == nil or ok[v] == true
    end
    local gx, gy = pb.ix, pb.iy
    local open, gcost, par, pdir, closed = heap(), {}, {}, {}, {}
    for l = 0, 1 do
      local kk = key(l, pa.ix, pa.iy)
      gcost[kk] = 0
      open.push(0, kk)
    end
    local goal
    local expanded = 0
    while not open.empty() do
      local cur = open.pop()
      if not closed[cur] then
        closed[cur] = true
        expanded = expanded + 1
        if expanded > 40000 then break end
        local iy = cur % ny
        local t = cur // ny
        local ix = t % nx
        local l = t // nx
        if ix == gx and iy == gy then goal = cur break end
        local gc = gcost[cur]
        local pd = pdir[cur]
        for di, d in ipairs(DIRS) do
          local jx, jy = ix + d[1], iy + d[2]
          if allowed(l, jx, jy) then
            local okmove = true
            if d[3] > 1.1 then okmove = allowed(l, ix + d[1], iy) and allowed(l, ix, iy + d[2]) end
            if okmove then
              local nk = key(l, jx, jy)
              if not closed[nk] then
                local c = gc + d[3]
                if pd and pd ~= di then c = c + TURN end
                -- layer preference: top vertical, bottom horizontal
                if (l == 0 and d[2] == 0) or (l == 1 and d[1] == 0) then c = c + 0.35 end
                if gcost[nk] == nil or c < gcost[nk] then
                  gcost[nk] = c par[nk] = cur pdir[nk] = di
                  local hx, hy = abs(jx - gx), abs(jy - gy)
                  open.push(c + max(hx, hy) + 0.414 * min(hx, hy), nk)
                end
              end
            end
          end
        end
        -- via
        local ol = 1 - l
        if allowed(ol, ix, iy) and allowed(l, ix + 1, iy) and allowed(l, ix - 1, iy) and allowed(l, ix, iy + 1) and allowed(l, ix, iy - 1) then
          local nk = key(ol, ix, iy)
          if not closed[nk] then
            local c = gc + VIA
            if gcost[nk] == nil or c < gcost[nk] then
              gcost[nk] = c par[nk] = cur pdir[nk] = nil
              local hx, hy = abs(ix - gx), abs(iy - gy)
              open.push(c + max(hx, hy) + 0.414 * min(hx, hy), nk)
            end
          end
        end
      end
    end
    if not goal then return nil end
    local pathc, cur = {}, goal
    while cur do
      local iy = cur % ny
      local t = cur // ny
      pathc[#pathc + 1] = { l = t // nx, ix = t % nx, iy = iy }
      cur = par[cur]
    end
    return pathc
  end

  local routed = {}
  for nid, net in ipairs(nets) do
    local p = route(net, nid)
    if p then
      routed[#routed + 1] = p
      for _, c in ipairs(p) do
        for _, d in ipairs({ { 0, 0 }, { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 } }) do
          local kk = key(c.l, c.ix + d[1], c.iy + d[2])
          local v = occ[kk]
          if v == nil or v < 0 then occ[kk] = nid end
        end
      end
    end
  end

  -- ---------------------------------------------------------- drawing
  local lw = 1.7
  -- board outline and mounting holes
  C.layer(1)
  C.rect(0.3, 0.55, W - 0.6, H - 1.1)
  C.stroke(P.edge, 0.8)
  C.layer(2)
  -- bottom layer traces, then vias, then top layer traces
  local vias = {}
  local function strokepath(p, layer, col)
    local pts = {}
    local flush = function()
      if #pts >= 2 then
        -- drop collinear points
        local q = { pts[1] }
        for i = 2, #pts - 1 do
          local a, b, c = q[#q], pts[i], pts[i + 1]
          if (b[1] - a[1]) * (c[2] - b[2]) - (b[2] - a[2]) * (c[1] - b[1]) ~= 0 then q[#q + 1] = b end
        end
        q[#q + 1] = pts[#pts]
        local xy = {}
        for i, v in ipairs(q) do xy[i] = { X(v[1]), Y(v[2]) } end
        C.poly(xy, false)
        C.stroke(col, lw, { cap = 1, join = 1 })
      end
      pts = {}
    end
    for i, c in ipairs(p) do
      if c.l == layer then
        pts[#pts + 1] = { c.ix, c.iy }
      else
        flush()
      end
      local nxt = p[i + 1]
      if nxt and nxt.l ~= c.l then vias[#vias + 1] = { c.ix, c.iy } end
    end
    flush()
  end
  for _, p in ipairs(routed) do strokepath(p, 1, P.bot) end
  C.layer(3)
  for _, p in ipairs(routed) do strokepath(p, 0, P.top) end

  -- bodies, pads, silkscreen
  C.layer(4)
  for _, c in ipairs(comps) do
    if c.kind == "qfp" then
      local x0, y0 = X(c.bx), Y(c.by)
      C.frect(x0, y0, c.body * g, c.body * g, P.body)
      C.srect(x0, y0, c.body * g, c.body * g, P.silk, 0.6)
      C.fcircle(x0 + 0.2, y0 + 0.2, 0.05, P.silk)
      for _, p in ipairs(pins) do
        if p.c == c then
          local px, py = X(p.ix), Y(p.iy)
          local hw = 0.045
          if p.row == "S" then C.frect(px - hw, py, 2 * hw, y0 - py, P.top)
          elseif p.row == "N" then C.frect(px - hw, y0 + c.body * g, 2 * hw, py - y0 - c.body * g, P.top)
          elseif p.row == "W" then C.frect(px, py - hw, x0 - px, 2 * hw, P.top)
          else C.frect(x0 + c.body * g, py - hw, px - x0 - c.body * g, 2 * hw, P.top) end
        end
      end
      C.text(x0 + c.body * g / 2, y0 + c.body * g / 2, c.ref, { size = 5, col = P.silk, anchor = "c" })
    elseif c.kind == "soic" then
      local x0, y0 = X(c.bx), Y(c.by)
      C.frect(x0, y0, c.body * g, c.bh * g, P.body)
      C.srect(x0, y0, c.body * g, c.bh * g, P.silk, 0.6)
      C.fcircle(x0 + 0.17, y0 + c.bh * g - 0.17, 0.045, P.silk)
      for _, p in ipairs(pins) do
        if p.c == c then
          local px, py = X(p.ix), Y(p.iy)
          if p.row == "W" then C.frect(px, py - 0.045, x0 - px, 0.09, P.top)
          else C.frect(x0 + c.body * g, py - 0.045, px - x0 - c.body * g, 0.09, P.top) end
        end
      end
      C.text(x0 + c.body * g / 2, y0 + c.bh * g / 2, c.ref, { size = 4.6, col = P.silk, anchor = "c", rot = 90 })
    elseif c.kind == "hdr" then
      local x0, y0 = X(c.x0), Y(c.y0)
      C.srect(x0, y0, c.w * g, c.h * g, P.silk, 0.6)
      for _, p in ipairs(pins) do
        if p.c == c then
          C.fcircle(X(p.ix), Y(p.iy), 0.11, P.top)
          C.fcircle(X(p.ix), Y(p.iy), 0.045, P.bg)
        end
      end
      C.text(x0 + c.w * g + 0.06, y0 + c.h * g, c.ref, { size = 4.6, col = P.dimsilk, anchor = "nw" })
    else
      local x0, y0 = X(c.x0), Y(c.y0)
      C.srect(x0 + 0.08, y0 + 0.08, (c.w - 1) * g, (c.h - 1) * g, P.silk, 0.5)
      for _, pid in ipairs({ c.a, c.b }) do
        C.frect(X(pins[pid].ix) - 0.07, Y(pins[pid].iy) - 0.07, 0.14, 0.14, P.top)
      end
      if not c.vert then
        C.text(x0 + c.w * g / 2, y0 + c.h * g + 0.05, c.ref, { size = 4, col = P.dimsilk, anchor = "s" })
      else
        C.text(x0 + c.w * g + 0.05, y0 + c.h * g / 2, c.ref, { size = 4, col = P.dimsilk, anchor = "w" })
      end
    end
  end
  -- vias over everything
  C.layer(5)
  for _, v in ipairs(vias) do
    C.fcircle(X(v[1]), Y(v[2]), 0.11, P.top)
    C.fcircle(X(v[1]), Y(v[2]), 0.04, P.bg)
  end
  for _, h in ipairs(holes) do
    C.scircle(h[1], h[2], 0.2, P.edge, 0.8)
    C.fcircle(h[1], h[2], 0.12, P.bg)
    C.scircle(h[1], h[2], 0.12, P.dimsilk, 0.5)
  end

  -- instrument furniture
  local fx0, fx1, fy0, fy1 = 0.3, W - 0.3, 0.55, H - 0.55
  hud.brackets(C, fx0 - 0.12, fy0 - 0.12, fx1 + 0.12, fy1 + 0.12, 0.5, P.top, 0.8)
  C.text(fx0 + 0.8, fy0 - 0.3, string.format("CS-BRD-A  L1 L2  SEED %04d", env.seed), { size = 4.6, col = P.silk, anchor = "w" })
  C.text(fx0 + 0.8, fy1 + 0.3, string.format("%d NETS  %d VIAS", #routed, #vias), { size = 4.6, col = P.silk, anchor = "w" })
end

return D
