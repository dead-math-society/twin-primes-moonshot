-- design_network: an arc diagram of a graph with planted communities. Seventy
-- two nodes stand on a vertical spine, grouped by community. Every edge is a
-- half ellipse that bulges left or right of the spine. Edges inside a
-- community take its color, the few between communities are a neutral blue
-- grey. Node size follows degree, hubs are named. Modularity Q is computed
-- from the drawn graph. Five colors on cool paper.

local ink = require("sexy_ink")
local hex, mix = ink.hex, ink.mix
local sin, cos, pi, floor, sqrt, max, min = math.sin, math.cos, math.pi, math.floor, math.sqrt, math.max, math.min

local D = {}
D.desc = "Arc diagram of a 72 node graph in five communities, node size by degree. Five colors on cool paper."
D.pal = {
  bg = hex("#e6ecf3"), dot = hex("#c3cfdd"), ink = hex("#15213b"), grey = hex("#8a9ab3"),
  comm = { hex("#e4472b"), hex("#2a5bd7"), hex("#0f9d8f"), hex("#e39a0a"), hex("#9340a8") },
}

function D.draw(C, rng, env)
  local P, hud = D.pal, env.hud
  local W, H = C.W, C.H
  local N = 72
  local sx = W / 2
  local ytop, ybot = H - 1.7, 1.7
  local pitch = (ytop - ybot) / (N - 1)

  -- communities as contiguous blocks down the spine
  local sizes, left = {}, N
  for k = 1, 4 do sizes[k] = rng.int(10, 18) left = left - sizes[k] end
  sizes[5] = left
  local nodes, blocks = {}, {}
  for k = 1, 5 do
    blocks[k] = { first = #nodes + 1 }
    for _ = 1, sizes[k] do
      local i = #nodes + 1
      nodes[i] = { c = k, y = ytop - (i - 1) * pitch, w = 0.3 + 2.2 * rng.u() ^ 3, deg = 0 }
    end
    blocks[k].last = #nodes
  end

  -- stochastic block model, hubs get more edges
  local edges = {}
  for i = 1, N - 1 do
    for j = i + 1, N do
      local a, b = nodes[i], nodes[j]
      local p = a.w * b.w * ((a.c == b.c) and 0.8 or 0.02)
      if rng.chance(min(0.95, p)) then
        edges[#edges + 1] = { i = i, j = j, c = (a.c == b.c) and a.c or 0, s = rng.chance(0.5) and 1 or -1 }
        a.deg, b.deg = a.deg + 1, b.deg + 1
      end
    end
  end
  local E = #edges
  -- modularity of the planted partition
  local Q = 0
  for k = 1, 5 do
    local ein, dsum = 0, 0
    for _, e in ipairs(edges) do if e.c == k then ein = ein + 1 end end
    for i = blocks[k].first, blocks[k].last do dsum = dsum + nodes[i].deg end
    Q = Q + ein / E - (dsum / (2 * E)) ^ 2
  end

  -- paper dots
  C.layer(1)
  for i = 0, floor(W / 0.5) do
    for j = 0, floor(H / 0.5) do C.fcircle(0.25 + i * 0.5, 0.25 + j * 0.5, 0.012, P.dot) end
  end

  -- edges, the longest first so short arcs stay on top. Between communities first.
  table.sort(edges, function(a, b)
    if (a.c == 0) ~= (b.c == 0) then return a.c == 0 end
    return (a.j - a.i) > (b.j - b.i)
  end)
  C.layer(2)
  for _, e in ipairs(edges) do
    local ya, yb = nodes[e.i].y, nodes[e.j].y
    local ym, r = (ya + yb) / 2, (ya - yb) / 2
    local rx = min(r, 2.45) * (e.c == 0 and 1 or rng.range(0.85, 1))
    local pts = {}
    for t = 0, 24 do
      local a = pi * t / 24
      pts[#pts + 1] = { sx + e.s * rx * sin(a), ym + r * cos(a) }
    end
    local col = e.c == 0 and P.grey or P.comm[e.c]
    C.spoly(pts, col, e.c == 0 and 0.45 or 0.6, false, { join = 1 })
  end

  -- spine, community stems and nodes
  C.layer(3)
  for k = 1, 5 do
    local f, l = blocks[k].first, blocks[k].last
    C.line(sx, nodes[f].y, sx, nodes[l].y, P.comm[k], 3.2, { cap = 1 })
  end
  local hubs = {}
  for i = 1, N do hubs[i] = i end
  table.sort(hubs, function(a, b) return nodes[a].deg > nodes[b].deg end)
  local ishub = {}
  for k = 1, 7 do ishub[hubs[k]] = k end
  for i = 1, N do
    local n = nodes[i]
    local r = 0.04 + 0.016 * sqrt(n.deg)
    C.fcircle(sx, n.y, r + 0.03, P.bg)
    C.fcircle(sx, n.y, r, P.comm[n.c])
    if ishub[i] then C.scircle(sx, n.y, r + 0.06, P.ink, 0.6) end
  end
  local fill = mix(P.bg, { 1, 1, 1 }, 0.5)
  for i = 1, N do
    if ishub[i] then
      local side = (ishub[i] % 2 == 0) and 1 or -1
      C.text(sx + side * 0.3, nodes[i].y, string.format("N%03d", i), { size = 4.2, col = P.ink, anchor = side > 0 and "w" or "e", fill = fill })
    end
  end

  -- community index bars on the left edge
  C.layer(4)
  for k = 1, 5 do
    local y0, y1 = nodes[blocks[k].first].y + pitch / 2, nodes[blocks[k].last].y - pitch / 2
    C.line(0.5, y0, 0.5, y1, P.comm[k], 2.2)
    C.text(0.66, (y0 + y1) / 2, string.format("C%d  N=%d", k, sizes[k]), { size = 4.2, col = P.ink, anchor = "w", rot = 90, fill = fill })
  end
  hud.brackets(C, 0.22, 0.45, W - 0.22, H - 0.45, 0.5, P.ink, 0.8)
  C.text(0.9, H - 0.62, "COMMUNITY GRAPH", { size = 5.2, col = P.ink, anchor = "nw", fill = fill })
  C.text(0.9, 0.62, string.format("N=%d  E=%d  Q=%.2f  SEED %04d", N, E, Q, env.seed), { size = 4.2, col = P.ink, anchor = "sw", fill = fill })
  C.frect(W - 0.07, 0, 0.07, H, P.ink)
end

return D
