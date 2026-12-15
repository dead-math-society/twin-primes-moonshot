-- design_database: a B+tree index over a heap table. One root page, four
-- internal pages and eight leaf pages hold the keys of 32 rows. A cable of
-- thin wires runs from each leaf to the row it names. An orange query path
-- walks root, internal, leaf and lands on its row. White line work on teal.

local ink = require("sexy_ink")
local hex, mix = ink.hex, ink.mix
local floor = math.floor

local D = {}
D.desc = "B+tree index with leaf wires into a heap table and one highlighted query path. White and orange on teal."
D.pal = {
  bg = hex("#0a5560"), panel = hex("#0f6f7b"), panel2 = hex("#16899a"), dark = hex("#063840"),
  line = hex("#dcf8f4"), mint = hex("#7fe3d6"), orange = hex("#ff8a3d"), ink = hex("#eafffb"),
}

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local dim = mix(P.bg, P.mint, 0.4)
  local zebra = mix(P.bg, P.panel, 0.55)

  -- keys: leaf i holds ids from (i-1)*1250 to i*1250, four of them
  local leaves = {}
  for i = 1, 8 do
    local ks = {}
    while #ks < 4 do
      local k = (i - 1) * 1250 + rng.int(0, 1249)
      local dup = false
      for _, v in ipairs(ks) do if v == k then dup = true end end
      if not dup then ks[#ks + 1] = k end
    end
    table.sort(ks)
    leaves[i] = ks
  end
  local TL, TE = 5, 2                       -- the query lands in leaf 5, entry 2
  local target = leaves[TL][TE]

  -- geometry
  local lx = {}
  for i = 1, 8 do lx[i] = (W - 4.7) / 2 + 0.25 + (i - 1) * 0.6 end
  local yR, hR = H - 3.3, 0.62
  local yI, hI = H - 5.9, 0.62
  local yL, hL = H - 8.6, 1.45
  local yT = H - 11.6
  local rowh = 0.2
  local nrows = floor((yT - 0.25 - 1.1) / rowh)

  -- a row of cells, each { w, t, ptr, hot }. Returns the cell centers.
  local function page(cx, ytop, h, spec)
    local tw = 0
    for _, c in ipairs(spec) do tw = tw + c.w end
    local x, cen = cx - tw / 2, {}
    C.frect(x, ytop - h, tw, h, P.panel)
    for i, c in ipairs(spec) do
      cen[i] = x + c.w / 2
      if c.hot then C.frect(x, ytop - h, c.w, h, P.orange) end
      if c.ptr then C.fcircle(cen[i], ytop - h / 2, 0.04, c.hot and P.dark or P.mint) end
      if c.t then C.text(cen[i], ytop - h / 2, c.t, { size = 3.0, col = c.hot and P.dark or P.ink }) end
      if i > 1 then C.line(x, ytop, x, ytop - h, P.line, 0.3) end
      x = x + c.w
    end
    C.srect(cx - tw / 2, ytop - h, tw, h, P.line, 0.6)
    return cen
  end
  local function link(x0, y0, x1, y1, col, lw)
    local ym = (y0 + y1) / 2
    C.spoly({ { x0, y0 }, { x0, ym }, { x1, ym }, { x1, y1 } }, col, lw)
  end

  -- pages. Root keys 2500 5000 7500, internal keys 1250 3750 6250 8750
  local rk = { 2500, 5000, 7500 }
  local rootspec = { { w = .2, ptr = true }, { w = .7, t = "2500" }, { w = .2, ptr = true }, { w = .7, t = "5000", hot = true },
    { w = .2, ptr = true, hot = true }, { w = .7, t = "7500" }, { w = .2, ptr = true } }
  local intx = {}
  for j = 1, 4 do intx[j] = (lx[2 * j - 1] + lx[2 * j]) / 2 end

  C.layer(1)
  hud.grid(C, 0, 0, W, H, 0.25, 4, mix(P.bg, P.mint, 0.04), mix(P.bg, P.mint, 0.1), 0.25)
  hud.brackets(C, 0.22, 0.45, W - 0.22, H - 0.45, 0.5, P.line, 0.8)

  -- links first, so pages sit on top
  C.layer(2)
  local rootcen = { W / 2 - 1.35, W / 2 - 0.45, W / 2 + 0.45, W / 2 + 1.35 }
  for j = 1, 4 do link(rootcen[j], yR - hR, intx[j], yI, dim, 0.6) end
  for j = 1, 4 do
    link(intx[j] - 0.35, yI - hI, lx[2 * j - 1], yL, dim, 0.6)
    link(intx[j] + 0.35, yI - hI, lx[2 * j], yL, dim, 0.6)
  end

  -- the heap table
  local tx0, tx1 = 1.35, W - 0.5
  local cw = { 0.75, 0.7, 1.4, 0.9, 0.4 }
  local cx = { tx0 }
  for i = 1, 5 do cx[i + 1] = cx[i] + cw[i] end
  C.layer(3)
  C.frect(tx0, yT - 0.25, tx1 - tx0, 0.25, P.panel2)
  for i, nm in ipairs({ "RID", "ID", "NAME", "BAL", "OK" }) do
    C.text(cx[i] + 0.06, yT - 0.125, nm, { size = 3.0, col = P.ink, anchor = "w" })
  end
  -- 32 rows hold the leaf keys, drawn in random positions
  local pos, slot = {}, {}
  for r = 1, nrows do pos[r] = r end
  for r = nrows, 2, -1 do local s = rng.int(1, r) pos[r], pos[s] = pos[s], pos[r] end
  local rowof, ids, n = {}, {}, 0
  for i = 1, 8 do for k = 1, 4 do n = n + 1 rowof[n] = pos[n] ids[pos[n]] = leaves[i][k] end end
  for r = 1, nrows do
    local y = yT - 0.25 - (r - 1) * rowh
    local hot = (ids[r] == target)
    C.frect(tx0, y - rowh, tx1 - tx0, rowh, hot and mix(P.panel, P.orange, 0.75) or (r % 2 == 0 and P.panel or zebra))
    local id = ids[r] or rng.int(0, 9999)
    local tc = hot and P.dark or P.ink
    C.text(cx[1] + 0.06, y - rowh / 2, string.format("%04X", rng.int(0, 65535)), { size = 2.8, col = hot and P.dark or P.mint, anchor = "w" })
    C.text(cx[2] + 0.06, y - rowh / 2, string.format("%04d", id), { size = 2.8, col = tc, anchor = "w" })
    C.frect(cx[3] + 0.06, y - rowh / 2 - 0.025, 0.15 + 1.1 * rng.u(), 0.05, hot and P.dark or dim)
    C.frect(cx[4] + 0.06, y - rowh / 2 - 0.025, 0.7 * rng.u(), 0.05, hot and P.dark or mix(P.panel, P.orange, 0.6))
    if rng.chance(0.7) then C.frect(cx[5] + 0.12, y - rowh / 2 - 0.035, 0.07, 0.07, hot and P.dark or P.mint) end
    if r % 15 == 0 then C.line(tx0, y - rowh, tx1, y - rowh, P.line, 0.5) end
  end
  C.srect(tx0, yT - 0.25 - nrows * rowh, tx1 - tx0, 0.25 + nrows * rowh, P.line, 0.6)

  -- the pages
  C.layer(4)
  page(W / 2, yR, hR, rootspec)
  for j = 1, 4 do
    local hotp = (j == 3)
    page(intx[j], yI, hI, { { w = .2, ptr = true, hot = hotp }, { w = .5, t = string.format("%04d", (2 * j - 1) * 1250), hot = hotp },
      { w = .2, ptr = true } })
  end
  for i = 1, 8 do
    local x = lx[i] - 0.25
    C.frect(x, yL - hL, 0.5, hL, P.panel)
    C.frect(x, yL - 0.2, 0.5, 0.2, P.panel2)
    C.text(lx[i], yL - 0.1, string.format("L%d", i), { size = 2.8, col = P.ink })
    for k = 1, 4 do
      local yy = yL - 0.2 - (k - 1) * 0.3
      local hot = (i == TL and k == TE)
      if hot then C.frect(x, yy - 0.3, 0.5, 0.3, P.orange) end
      C.text(x + 0.04, yy - 0.15, string.format("%04d", leaves[i][k]), { size = 2.9, col = hot and P.dark or P.ink, anchor = "w" })
      C.fcircle(x + 0.44, yy - 0.15, 0.03, hot and P.dark or P.mint)
      if k > 1 then C.line(x, yy, x + 0.5, yy, P.line, 0.25) end
    end
    C.srect(x, yL - hL, 0.5, hL, P.line, 0.6)
  end

  -- wires from the bottom of each leaf, down a bus, along a lane, into the row
  C.layer(5)
  local wires = {}
  n = 0
  for i = 1, 8 do for k = 1, 4 do
    n = n + 1
    wires[n] = { sx = lx[i] - 0.2 + (k - 1) * 0.13, r = rowof[n], hot = (i == TL and k == TE) }
  end end
  table.sort(wires, function(a, b) return a.r > b.r end)
  local sy = yL - hL
  local function route(w, idx, col, lw)
    local ry = yT - 0.25 - (w.r - 0.5) * rowh
    local by, gx = sy - 0.1 - idx * 0.03, 0.5 + idx * 0.025
    C.spoly({ { w.sx, sy }, { w.sx, by }, { gx, by }, { gx, ry }, { tx0, ry } }, col, lw)
    return ry
  end
  for idx, w in ipairs(wires) do
    if not w.hot then route(w, idx - 1, dim, 0.3) end
  end
  for idx, w in ipairs(wires) do
    if w.hot then
      local ry = route(w, idx - 1, P.orange, 1.3)
      C.fpoly({ { tx0 + 0.02, ry }, { tx0 - 0.12, ry + 0.06 }, { tx0 - 0.12, ry - 0.06 } }, P.orange)
    end
  end
  -- the query path through the tree
  link(rootcen[3], yR - hR, intx[3], yI, P.orange, 1.3)
  link(intx[3] - 0.35, yI - hI, lx[5], yL, P.orange, 1.3)

  -- legends
  C.layer(6)
  local fill = mix(P.bg, P.dark, 0.5)
  C.text(0.78, H - 0.62, "B+TREE INDEX", { size = 5.4, col = P.ink, anchor = "nw" })
  C.text(0.78, H - 1.0, "ROOT  INTERNAL  LEAF  HEAP", { size = 3.9, col = P.mint, anchor = "nw" })
  C.text(0.78, H - 1.75, string.format("SELECT * FROM T WHERE ID = %04d;", target), { size = 4.0, col = P.orange, anchor = "nw", fill = fill })
  C.text(0.45, yI - hI / 2, "INTERNAL", { size = 3.8, col = P.mint, anchor = "c", rot = 90 })
  C.text(0.45, yL - hL / 2, "LEAF PAGES", { size = 3.8, col = P.mint, anchor = "c", rot = 90 })
  C.text(0.78, 0.7, string.format("8 LEAVES  %d ROWS  SEED %04d", nrows, env.seed), { size = 3.9, col = P.mint, anchor = "sw", fill = fill })
  -- a drum icon
  for k = 2, 0, -1 do
    local x, y, rx, ry = W - 1.0, H - 0.95 - k * 0.3, 0.3, 0.09
    C.rect(x - rx, y - 0.2, 2 * rx, 0.2) C.fill(P.panel)
    C.ellipse(x, y - 0.2, rx, ry) C.fill(P.panel)
    C.moveto(x - rx, y) C.lineto(x - rx, y - 0.2) C.moveto(x + rx, y) C.lineto(x + rx, y - 0.2) C.stroke(P.line, 0.6)
    for t = 0, 12 do
      local a = math.pi * (1 + t / 12)
      if t == 0 then C.moveto(x + rx * math.cos(a), y - 0.2 + ry * math.sin(a)) else C.lineto(x + rx * math.cos(a), y - 0.2 + ry * math.sin(a)) end
    end
    C.stroke(P.line, 0.6)
    C.ellipse(x, y, rx, ry) C.fill(P.panel2) C.ellipse(x, y, rx, ry) C.stroke(P.line, 0.6)
  end
end

return D
