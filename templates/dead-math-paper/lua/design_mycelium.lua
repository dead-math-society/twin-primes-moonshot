-- design_mycelium: a fungal culture growing from eight spores. Tips advance by
-- a noisy walk, fork at random, and stop where they meet another hypha, which
-- leaves a fusion knot. The older the branch, the thicker and paler. Pale
-- orchid threads with a soft halo on aubergine, peach spores and primordia.

local ink = require("sexy_ink")
local hex, mix, ramp = ink.hex, ink.mix, ink.ramp
local sin, cos, pi, floor, max, min = math.sin, math.cos, math.pi, math.floor, math.max, math.min

local D = {}
D.desc = "Hyphae growing from eight spores, fusing where they meet, with primordia. Orchid on aubergine."
D.pal = {
  bg = hex("#13081d"), halo = hex("#3b1f5e"), t1 = hex("#f6ebff"), t2 = hex("#b48cf0"), t3 = hex("#6a43a6"),
  spore = hex("#ffb084"), line = hex("#7a55ad"), ink = hex("#dcc8f7"),
}

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local x0, x1, y0, y1 = 0.42, W - 0.42, 0.85, H - 0.85
  local cell, st = 0.03, 0.04

  -- growth, all tips in step
  local occ, hy, tips, fusions = {}, {}, {}, {}
  local function key(x, y) return floor(x / cell) * 4096 + floor(y / cell) end
  local function newhypha(x, y, ang, gen, born, parent)
    local h = { id = #hy + 1, gen = gen, parent = parent, pts = { { x, y } }, bias = rng.sym(0.045) }
    hy[#hy + 1] = h
    tips[#tips + 1] = { x = x, y = y, ang = ang, h = h, born = born, alive = true }
    return h
  end
  local seeds = {}
  for k = 1, 8 do
    local sx, sy = rng.range(1.3, W - 1.3), y1 - 1.2 - (k - 1) * (y1 - y0 - 2.4) / 7
    seeds[k] = { x = sx, y = sy, t0 = rng.int(1, 180) }
  end
  for step = 1, 640 do
    for _, s in ipairs(seeds) do
      if s.t0 == step then
        local n = rng.int(6, 9)
        for j = 0, n - 1 do newhypha(s.x, s.y, 2 * pi * j / n + rng.sym(0.3), 0, step, 0) end
      end
    end
    for ti = 1, #tips do
      local t = tips[ti]
      if t.alive then
        t.ang = t.ang + rng.sym(0.22) + t.h.bias
        local nx, ny = t.x + st * cos(t.ang), t.y + st * sin(t.ang)
        if nx < x0 or nx > x1 or ny < y0 or ny > y1 then
          t.alive = false
        else
          local o = occ[key(nx, ny)]
          local mine = o and (o.h == t.h.id or o.h == t.h.parent) and step - o.s < 24
          if o and not mine then
            t.h.pts[#t.h.pts + 1] = { nx, ny }
            fusions[#fusions + 1] = { nx, ny }
            t.alive = false
          else
            t.x, t.y = nx, ny
            occ[key(nx, ny)] = { h = t.h.id, s = step }
            t.h.pts[#t.h.pts + 1] = { nx, ny }
            if #t.h.pts > 10 and rng.chance(0.1) then
              local side = rng.chance(0.5) and 1 or -1
              newhypha(nx, ny, t.ang + side * rng.range(0.6, 1.2), t.h.gen + 1, step, t.h.id)
            end
          end
        end
      end
    end
  end

  -- frame furniture under the threads
  C.layer(1)
  hud.brackets(C, 0.22, 0.45, W - 0.22, H - 0.45, 0.55, P.line, 0.8)

  -- halo, then threads, thickest and palest for the oldest
  C.layer(2)
  for _, h in ipairs(hy) do
    if #h.pts > 2 then
      C.poly(h.pts, false)
      C.stroke(P.halo, max(0.8, 2.6 - 0.25 * h.gen), { cap = 1, join = 1 })
    end
  end
  C.layer(3)
  for _, h in ipairs(hy) do
    if #h.pts > 2 then
      local col = ramp({ P.t1, P.t2, P.t3 }, h.gen / 9)
      C.poly(h.pts, false)
      C.stroke(col, max(0.25, 0.85 - 0.09 * h.gen), { cap = 1, join = 1 })
    end
  end

  -- fusion knots
  C.layer(4)
  for _, f in ipairs(fusions) do C.fcircle(f[1], f[2], 0.028, P.t1) end

  -- spores and primordia
  local fill = mix(P.bg, P.halo, 0.5)
  for k, s in ipairs(seeds) do
    C.fcircle(s.x, s.y, 0.09, P.spore)
    C.scircle(s.x, s.y, 0.17, P.spore, 0.6)
    C.text(s.x + 0.25, s.y + 0.05, string.format("S%d", k), { size = 4.4, col = P.spore, anchor = "sw", fill = fill })
  end
  for k = 1, 6 do
    local f = fusions[rng.int(1, #fusions)]
    C.scircle(f[1], f[2], 0.13, P.spore, 0.5, { dash = { 1.2, 1.2 } })
    C.fcircle(f[1], f[2], 0.05, P.spore)
    local right = f[1] < W / 2
    C.text(f[1] + (right and 0.2 or -0.2), f[2] - 0.08, string.format("PIN %02d", k), { size = 3.8, col = P.ink, anchor = right and "nw" or "ne", fill = fill })
  end

  -- legends
  C.text(0.78, H - 0.62, "MYCELIUM", { size = 5.4, col = P.t1, anchor = "nw", fill = fill })
  C.text(0.78, H - 1.0, "HYPHAL CULTURE  8 SPORES", { size = 3.9, col = P.t2, anchor = "nw", fill = fill })
  C.text(0.78, 0.7, string.format("HYPHAE %d  FUSIONS %d  PLATE %04d", #hy, #fusions, env.seed), { size = 3.9, col = P.t2, anchor = "sw", fill = fill })
  C.frect(W - 2.0, 1.15, 1.2, 0.5, fill)
  C.line(W - 1.9, 1.35, W - 0.9, 1.35, P.ink, 0.9)
  C.line(W - 1.9, 1.27, W - 1.9, 1.43, P.ink, 0.7) C.line(W - 0.9, 1.27, W - 0.9, 1.43, P.ink, 0.7)
  C.text(W - 1.4, 1.5, "1 MM", { size = 4, col = P.ink, anchor = "s", fill = fill })
  hud.cross(C, 0.5, 1.05, 0.09, P.line, 0.5)
  hud.cross(C, W - 0.5, H - 1.05, 0.09, P.line, 0.5)
end

return D
