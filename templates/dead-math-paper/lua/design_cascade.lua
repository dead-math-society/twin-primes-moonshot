-- design_cascade: elementary cellular automata, one cascade down the band.
-- Rule 90 from a few seeds, rule 30, then rule 110 on a ring. In the rule 110
-- stretch the periodic background (the ether, period 7 in time) is dim and
-- the cells that break it, the gliders, are hot. Amber and red on charcoal.

local ink = require("sexy_ink")
local hex, mix = ink.hex, ink.mix

local D = {}
D.desc = "Rule 90, 30 and 110 cascade, gliders picked out of the dim ether. Amber and red on warm charcoal."
D.pal = {
  bg = hex("#13100e"), grid = hex("#2b221a"), line = hex("#a27a3c"), dim = hex("#a2631a"),
  amber = hex("#ffa81f"), hot = hex("#ffe3a0"), red = hex("#e8472a"), ink = hex("#f0b04a"),
  rdim = hex("#6b2216"), edim = hex("#4a2e10"),
}

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local N, cs = 56, 0.08
  local x0 = 0.78
  local ytop = H - 1.55
  local rows = math.floor((H - 3.1) / cs)

  -- the three stretches
  local n90, n30 = math.floor(rows * 0.2), math.floor(rows * 0.25)
  local seg = { { 90, n90 }, { 30, n30 }, { 110, rows - n90 - n30 } }

  local s = {}
  for i = 1, N do s[i] = rng.chance(0.07) and 1 or 0 end
  s[rng.int(1, N)] = 1
  local S, rule = { s }, { 90 }
  for _, g in ipairs(seg) do
    for _ = 1, g[2] do
      if #S >= rows then break end
      local p, q = S[#S], {}
      for i = 1, N do
        local l, m, r = p[(i - 2) % N + 1], p[i], p[i % N + 1]
        q[i] = (g[1] >> (4 * l + 2 * m + r)) & 1
      end
      S[#S + 1] = q rule[#S] = g[1]
    end
  end
  rows = #S
  local t110 = n90 + n30 + 1

  -- the ether: best shift of the period-7 recurrence over the rule 110 stretch
  local best, bm = 0, -1
  for dx = 0, N - 1 do
    local m, tot = 0, 0
    for t = t110 + 40, rows do
      for i = 1, N do
        tot = tot + 1
        if S[t][i] == S[t - 7][(i - 1 - dx) % N + 1] then m = m + 1 end
      end
    end
    if tot > 0 and m / tot > bm then bm = m / tot best = dx end
  end
  local function raw(t, i)
    i = (i - 1) % N + 1
    return t > t110 + 7 and t <= rows and S[t][i] ~= S[t - 7][(i - 1 - best) % N + 1]
  end
  -- a break counts when a neighbor breaks too, which drops isolated flicker
  local function broken(t, i)
    if not raw(t, i) then return false end
    return raw(t, i - 1) or raw(t, i + 1) or raw(t - 1, i) or raw(t + 1, i)
  end

  -- frame and instruments
  local fx0, fx1, fy0, fy1 = 0.28, W - 0.28, 0.5, H - 0.5
  C.layer(1)
  hud.brackets(C, fx0, fy0, fx1, fy1, 0.55, P.line, 0.8)
  for k = 0, 3 do
    local y = fy1 - 0.2 - k * 0.1
    C.line(fx0 + 0.75, y, fx0 + 0.75 + 1.1 - k * 0.2, y, P.amber, 0.9)
  end
  C.text(fx0 + 0.75, fy1 - 0.58, "CELLULAR AUTOMATON", { size = 5.2, col = P.ink, anchor = "nw" })
  C.text(fx0 + 0.75, fy0 + 0.33, string.format("N=%d  T=%d  SEED %04d", N, rows, env.seed), { size = 4.6, col = P.ink, anchor = "sw" })

  -- right-hand ruler, one tick per 5 rows, a figure per 50
  local rx = W - 0.62
  hud.ruler(C, rx, ytop - rows * cs, ytop, cs * 5, 10, 0.1, 0.2, P.line, 0.5, 1)
  for t = 0, rows, 50 do
    C.text(rx - 0.06, ytop - t * cs, string.format("%03d", t), { size = 4.0, col = P.ink, anchor = "e" })
  end

  -- the cells
  C.layer(2)
  local gap = cs * 0.86
  local off = (cs - gap) / 2
  local fade = 10
  for t = 1, rows do
    local y = ytop - t * cs
    local f = math.min(1, t / fade, (rows - t + 1) / (fade * 1.5))
    local r = rule[t]
    for i = 1, N do
      if S[t][i] == 1 then
        local col
        local j = rng.u()
        if r == 90 then col = mix(P.dim, P.amber, 0.55 + 0.45 * j)
        elseif r == 30 then col = mix(P.rdim, P.red, 0.35 + 0.65 * j)
        else
          if broken(t, i) then col = P.hot
          else col = mix(P.edim, P.dim, 0.4 + 0.6 * j) end
        end
        if f < 1 then col = mix(P.bg, col, f * f) end
        C.rect(x0 + (i - 1) * cs + off, y + off, gap, gap)
        C.fill(col)
      end
    end
  end

  -- stretch dividers and their rule numbers, left of the cells
  C.layer(3)
  local starts = { { 1, 90 }, { n90 + 1, 30 }, { n90 + n30 + 1, 110 } }
  for k, g in ipairs(starts) do
    local y = ytop - (g[1] - 1) * cs
    if k > 1 then C.line(x0 - 0.2, y, x0 + N * cs + 0.1, y, P.line, 0.5, { dash = { 1.5, 1.5 } }) end
    C.text(x0 - 0.12, y - 0.1, string.format("RULE %03d", g[2]), { size = 4.6, col = P.ink, anchor = "ne", rot = 90 })
  end

  -- callouts on the three hottest gliders of the rule 110 stretch
  local picks, used = {}, {}
  for t = t110 + 60, rows - 20 do
    local cnt, ci = 0, 0
    for i = 1, N do if broken(t, i) and S[t][i] == 1 then cnt = cnt + 1 ci = ci + i end end
    if cnt >= 3 then picks[#picks + 1] = { t = t, i = math.floor(ci / cnt), n = cnt } end
  end
  table.sort(picks, function(a, b) return a.n > b.n end)
  local chosen = {}
  for _, p in ipairs(picks) do
    local ok = true
    for _, q in ipairs(chosen) do if math.abs(q.t - p.t) < 55 then ok = false end end
    if ok then chosen[#chosen + 1] = p end
    if #chosen == 3 then break end
  end
  for k, p in ipairs(chosen) do
    local tx, ty = x0 + (p.i - 0.5) * cs, ytop - p.t * cs
    C.scircle(tx, ty, 0.16, P.hot, 0.5)
    C.text(tx + 0.2, ty + 0.12, string.format("EVENT %02d", k), { size = 4.2, col = P.hot, anchor = "sw" })
  end

  -- registration crosses
  hud.cross(C, fx0 + 0.2, fy0 + 0.9, 0.09, P.line, 0.5)
  hud.cross(C, fx1 - 0.2, fy0 + 0.9, 0.09, P.line, 0.5)
end

return D
