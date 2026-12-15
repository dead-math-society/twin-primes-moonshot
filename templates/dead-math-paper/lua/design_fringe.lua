-- design_fringe: a community graph as an arc diagram along the head of the page.
-- Seventy-two nodes sit on one hairline near the top edge, in six communities.
-- Edges inside a community arch up toward the edge in the community's color,
-- the few edges between communities hang below the line in grey. A hairline
-- ruler at the foot of the page repeats the node positions, so the page is
-- framed between the two. No ground, no panel.

local F = require("sexy_frame")
local hex = require("sexy_ink").hex
local sin, pi, exp, min = math.sin, math.pi, math.exp, math.min

local D = {}
D.frame = true
D.inset = 0.6
D.desc = "Arc diagram of 72 nodes in six communities along the top edge, a node ruler along the foot."
D.pal = { hex("#2f3fbf"), hex("#0e9aa7"), hex("#d9480f") }

function D.draw(C, rng, env)
  local W, H = env.W, env.H
  local N, G, per = 72, 6, 12
  local x0, x1 = 1.5, W - 1.5
  local y0 = H - 2.0
  local function X(i) return x0 + (i - 1) * (x1 - x0) / (N - 1) end
  local function grp(i) return (i - 1) // per + 1 end
  local function col(g) return D.pal[(g - 1) % #D.pal + 1] end

  -- edges: dense inside a community, near neighbors first, a few between
  local edges, nin, nout = {}, 0, 0
  for i = 1, N do
    for j = i + 1, N do
      local same = grp(i) == grp(j)
      local p = same and 0.55 * exp(-(j - i - 1) / 4) or 0.012
      if rng.chance(p) then
        edges[#edges + 1] = { i, j, same }
        if same then nin = nin + 1 else nout = nout + 1 end
      end
    end
  end

  -- an arc: a half ellipse of half-width span/2 and height h, sign +1 above the line
  local function arc(i, j, h, sign)
    local xa, xb = X(i), X(j)
    local xm, hw = (xa + xb) / 2, (xb - xa) / 2
    for s = 0, 28 do
      local th = pi * s / 28
      local px, py = xm - hw * math.cos(th), y0 + sign * h * sin(th)
      if s == 0 then C.moveto(px, py) else C.lineto(px, py) end
    end
  end
  for _, e in ipairs(edges) do
    local span = X(e[2]) - X(e[1])
    if not e[3] then
      arc(e[1], e[2], 0.5 * (1 - exp(-span / 4)), -1)
      C.stroke(F.tint(F.grey, 0.55), 0.4)
    end
  end
  for _, e in ipairs(edges) do
    local span = X(e[2]) - X(e[1])
    if e[3] then
      arc(e[1], e[2], min(1.3, 0.45 * span + 0.05), 1)
      C.stroke(F.tint(col(grp(e[1])), 0.85), 0.5)
    end
  end

  -- the node line and the nodes
  C.line(X(1) - 0.35, y0, X(N) + 0.35, y0, F.pale, 0.4)
  for i = 1, N do C.fcircle(X(i), y0, 0.048, col(grp(i))) end

  -- the ruler at the foot repeats the node positions, community edges are long ticks
  local yr = 1.3
  C.line(X(1) - 0.35, yr, X(N) + 0.35, yr, F.pale, 0.5)
  for i = 1, N do
    local edge = (i - 1) % per == 0 or i % per == 0
    C.line(X(i), yr, X(i), yr + (edge and 0.2 or 0.09), F.pale, 0.5)
  end
  for g = 1, G do
    C.text((X((g - 1) * per + 1) + X(g * per)) / 2, yr - 0.14, string.format("C%d", g),
      { size = 3.4, col = F.grey, anchor = "n" })
  end
  C.text(x1 + 0.35, yr + 0.18, string.format("V=%d E=%d", N, nin + nout), { size = 3.4, col = F.grey, anchor = "se" })
end

return D
