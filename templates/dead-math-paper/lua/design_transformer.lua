-- design_transformer: an exploded isometric drawing of one decoder block of a
-- transformer language model. Tokens, embedding, attention matrix (causal),
-- add and norm, MLP, add and norm, logits, stacked along the residual stream
-- with guide lines and callouts. Cyan line and amber accent on navy.

local ink = require("sexy_ink")
local hex, mix = ink.hex, ink.mix

local D = {}
D.desc = "Exploded isometric stack of a transformer block with the residual stream and callouts. Cyan and amber on navy."
D.pal = {
  bg = hex("#071a38"), gridmin = hex("#0b2750"), gridmaj = hex("#10386b"),
  cyan = hex("#52d4ff"), dcyan = hex("#2b86b3"), amber = hex("#ffb44a"), white = hex("#dcefff"),
}

local C30, S30 = 0.8660254, 0.5

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local bg = P.bg

  -- graph paper under everything
  C.layer(1)
  hud.grid(C, 0, 0, W, H, 0.25, 4, P.gridmin, P.gridmaj, 0.3)

  local a = 2.1
  local cx = 2.45
  local pitch = 3.38
  local y0 = 2.7
  local th = 0.16

  local top, right, left = mix(bg, P.cyan, 0.15), mix(bg, P.cyan, 0.07), mix(bg, P.cyan, 0.24)

  -- screen position of plate-local (x, y, z) for a plate centered at (cx, cy)
  local function pt(cy, pa, pb, x, y, z)
    return cx + ((x - pa / 2) - (y - pb / 2)) * C30, cy + ((x - pa / 2) + (y - pb / 2)) * S30 + z
  end

  -- a box on a plate plane: footprint (x, y, dx, dy), from z0 to z0 + dz
  local function box(cy, pa, pb, x, y, dx, dy, z0, dz, tc, rc, lc, line, lw)
    local function q(...) -- list of {x, y, z}
      local pts = {}
      for i, v in ipairs({ ... }) do local X, Y = pt(cy, pa, pb, v[1], v[2], v[3]) pts[i] = { X, Y } end
      return pts
    end
    local z1 = z0 + dz
    local fr = q({ x, y, z0 }, { x + dx, y, z0 }, { x + dx, y, z1 }, { x, y, z1 })
    local fl = q({ x, y, z0 }, { x, y + dy, z0 }, { x, y + dy, z1 }, { x, y, z1 })
    local tp = q({ x, y, z1 }, { x + dx, y, z1 }, { x + dx, y + dy, z1 }, { x, y + dy, z1 })
    C.fpoly(fr, rc) C.fpoly(fl, lc) C.fpoly(tp, tc)
    C.spoly(fr, line, lw, true, { join = 1 }) C.spoly(fl, line, lw, true, { join = 1 }) C.spoly(tp, line, lw, true, { join = 1 })
  end

  local function plate(cy, pa, pb, thick)
    box(cy, pa, pb, 0, 0, pa, pb, 0, thick or th, top, right, left, P.cyan, 0.7)
  end

  local names = { "TOKENS", "EMBED", "ATTENTION", "ADD + NORM", "MLP 4X", "ADD + NORM", "LOGITS" }
  local cys = {}
  for k = 1, 7 do cys[k] = y0 + (k - 1) * pitch + 0.95 end

  -- exploded guide lines at the left and right vertices, then the residual axis
  C.layer(2)
  local dash = { dash = { 2.2, 2.2 } }
  for k = 1, 6 do
    for _, sx in ipairs({ -1, 1 }) do
      local X = cx + sx * a * C30
      C.line(X, cys[k], X, cys[k + 1], P.dcyan, 0.5, dash)
    end
  end
  C.line(cx, cys[1], cx, cys[7] + 1.0, P.amber, 0.8, { dash = { 3, 2 } })

  -- plates, lowest first
  C.layer(3)
  -- 1 tokens: a strip with six cubes
  do
    local cy, pb = cys[1], 0.7
    box(cy, a, pb, 0, 0, a, pb, 0, 0.08, top, right, left, P.cyan, 0.7)
    for i = 0, 5 do
      local w = 0.22
      box(cy, a, pb, 0.12 + i * 0.33, 0.24, w, w, 0.08, w, mix(bg, P.cyan, 0.45), mix(bg, P.cyan, 0.2), mix(bg, P.cyan, 0.34), P.cyan, 0.6)
    end
  end
  -- 2 embedding: a table of cells
  do
    local cy = cys[2]
    plate(cy, a, a)
    local nx, ny = 8, 6
    local cw, ch = (a - 0.4) / nx, (a - 0.4) / ny
    for i = 0, nx - 1 do for j = 0, ny - 1 do
      local v = rng.u()
      local col = mix(top, P.cyan, v * v * 0.8)
      local x, y = 0.2 + i * cw + 0.02, 0.2 + j * ch + 0.02
      local p1 = { pt(cy, a, a, x, y, th) }
      local p2 = { pt(cy, a, a, x + cw - 0.04, y, th) }
      local p3 = { pt(cy, a, a, x + cw - 0.04, y + ch - 0.04, th) }
      local p4 = { pt(cy, a, a, x, y + ch - 0.04, th) }
      C.fpoly({ p1, p2, p3, p4 }, col)
    end end
  end
  -- 3 attention: a causal matrix, softmax weights as intensity
  do
    local cy = cys[3]
    plate(cy, a, a, 0.2)
    local n = 6
    local cell = (a - 0.5) / n
    for i = 0, n - 1 do
      local wts, sum, mx = {}, 0, 0
      for j = 0, i do wts[j] = rng.u() ^ 2 + 0.08 sum = sum + wts[j] end
      for j = 0, i do wts[j] = wts[j] / sum mx = math.max(mx, wts[j]) end
      for j = 0, n - 1 do
        local x, y = 0.25 + j * cell + 0.02, 0.25 + (n - 1 - i) * cell + 0.02
        local col
        if j <= i then
          local w = wts[j] / mx
          col = (j == i or w > 0.97) and mix(top, P.amber, 0.35 + 0.65 * w) or mix(top, P.cyan, 0.1 + 0.85 * w)
        else
          col = mix(top, bg, 0.45)
        end
        local c = cell - 0.04
        C.fpoly({ { pt(cy, a, a, x, y, 0.2) }, { pt(cy, a, a, x + c, y, 0.2) }, { pt(cy, a, a, x + c, y + c, 0.2) }, { pt(cy, a, a, x, y + c, 0.2) } }, col)
      end
    end
  end
  -- 4 and 6: add and norm, a thin plate with a ring and a plus
  for _, k in ipairs({ 4, 6 }) do
    local cy = cys[k]
    plate(cy, a, a, 0.1)
    local X, Y = pt(cy, a, a, a / 2, a / 2, 0.1)
    C.ellipse(X, Y, 0.62, 0.31) C.stroke(P.amber, 0.9)
    C.moveto(X - 0.3, Y) C.lineto(X + 0.3, Y) C.moveto(X, Y - 0.14) C.lineto(X, Y + 0.14) C.stroke(P.amber, 0.9)
    -- small norm ticks along the front edge
    for i = 1, 9 do
      local x = i * a / 10
      local x1, y1 = pt(cy, a, a, x, 0, 0.1)
      C.moveto(x1, y1) C.lineto(x1, y1 + 0.07)
    end
    C.stroke(P.cyan, 0.4)
  end
  -- 5 MLP: a wide, narrow, wide mesh of nodes in the plate plane
  do
    local cy = cys[5]
    plate(cy, a, a, 0.2)
    local layers = { { 4, 0.45 }, { 7, 1.05 }, { 4, 1.65 } }
    local nodes = {}
    for li, L in ipairs(layers) do
      nodes[li] = {}
      for i = 1, L[1] do
        local y = 0.3 + (i - 1) * (a - 0.6) / (L[1] - 1)
        local X, Y = pt(cy, a, a, L[2], y, 0.2)
        nodes[li][i] = { X, Y }
      end
    end
    for li = 1, 2 do
      for _, p in ipairs(nodes[li]) do for _, q in ipairs(nodes[li + 1]) do
        if rng.chance(0.75) then C.line(p[1], p[2], q[1], q[2], mix(top, P.cyan, 0.5), 0.35) end
      end end
    end
    for _, L in ipairs(nodes) do for _, p in ipairs(L) do
      C.fcircle(p[1], p[2], 0.055, P.cyan)
    end end
  end
  -- 7 logits: bars of a distribution standing on the plate
  do
    local cy = cys[7]
    plate(cy, a, a, 0.1)
    local n = 8
    local hs, peak = {}, rng.int(2, 6)
    for i = 1, n do hs[i] = 0.12 + 1.15 * math.exp(-((i - peak) ^ 2) / 2.2) * (0.7 + 0.3 * rng.u()) end
    local bw = 0.18
    for i = n, 1, -1 do
      local x = 0.22 + (i - 1) * (a - 0.5) / (n - 1)
      local hot = (i == peak)
      box(cy, a, a, x, a / 2 - bw / 2, bw, bw, 0.1, hs[i],
        hot and mix(bg, P.amber, 0.85) or mix(bg, P.cyan, 0.5),
        hot and mix(bg, P.amber, 0.4) or mix(bg, P.cyan, 0.22),
        hot and mix(bg, P.amber, 0.65) or mix(bg, P.cyan, 0.36), hot and P.amber or P.cyan, 0.5)
    end
  end

  -- residual stream arrows in the gaps
  C.layer(4)
  for k = 1, 6 do
    local ya, yb = cys[k] + 0.36, cys[k + 1] - 0.62
    local ym = (ya + yb) / 2
    C.fpoly({ { cx - 0.07, ym - 0.09 }, { cx + 0.07, ym - 0.09 }, { cx, ym + 0.07 } }, P.amber)
  end
  C.text(cx + 0.14, cys[1] + 0.7, "RESIDUAL STREAM", { size = 3.6, col = P.amber, anchor = "w", rot = 90 })

  -- callouts at the right vertex of each plate
  C.layer(5)
  for k = 1, 7 do
    local vx = cx + a * C30 + 0.06
    local vy = cys[k] + 0.04
    local lx, ly = W - 0.55, vy + 0.34
    C.scircle(vx, vy, 0.045, P.white, 0.45)
    C.moveto(vx + 0.045, vy + 0.03) C.lineto(vx + 0.34, ly) C.lineto(lx, ly)
    C.stroke(P.white, 0.45)
    C.text(vx + 0.37, ly + 0.06, string.format("%02d", k), { size = 4.2, col = P.amber, anchor = "sw" })
    C.text(vx + 0.37 + 0.27, ly + 0.06, names[k], { size = 4.2, col = P.white, anchor = "sw" })
  end

  -- brace on the left for the repeated block
  local by0, by1 = cys[3] - 0.9, cys[6] + 0.7
  local bx = 0.36
  C.moveto(bx + 0.1, by0) C.lineto(bx, by0) C.lineto(bx, by1) C.lineto(bx + 0.1, by1)
  C.stroke(P.dcyan, 0.7)
  C.text(bx - 0.08, (by0 + by1) / 2, "N BLOCKS", { size = 4.2, col = P.cyan, anchor = "s", rot = 90 })

  -- frame and header
  hud.brackets(C, 0.2, 0.45, W - 0.2, H - 0.45, 0.45, P.dcyan, 0.7)
  C.text(W - 0.55, H - 0.9, "DECODER BLOCK", { size = 5.2, col = P.white, anchor = "ne" })
  C.text(W - 0.55, H - 1.12, "EXPLODED VIEW  ISO 30", { size = 4.0, col = P.dcyan, anchor = "ne" })
  C.text(0.7, 0.8, string.format("SEED %04d  SCALE 1:1", env.seed), { size = 4.2, col = P.dcyan, anchor = "sw" })
end

return D
