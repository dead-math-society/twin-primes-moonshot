-- design_traces: a six-trace bus of a circuit board, drawn as hairlines.
-- The bus leaves a chip at the lower-right corner, runs west along the foot
-- of the page, turns through 45 degrees and climbs the left margin. At
-- staggered heights one trace peels off to a copper pad until a single trace
-- is left, which turns again and runs along the head of the page to a test
-- point. Teal on white, no ground, no panel.

local F = require("sexy_frame")
local hex = require("sexy_ink").hex
local sqrt = math.sqrt

local D = {}
D.frame = true
D.inset = 1.2
D.desc = "Six teal traces from a chip at the lower right, along the foot, up the left margin, peeling to pads, one reaching the head."
D.pal = { trace = hex("#0e7c86"), copper = hex("#c47a1c") }

-- the polyline pts shifted by d to its left, mitred at the corners
local function offset(pts, d)
  local n = #pts
  local nx, ny = {}, {}
  for i = 1, n - 1 do
    local dx, dy = pts[i + 1][1] - pts[i][1], pts[i + 1][2] - pts[i][2]
    local len = sqrt(dx * dx + dy * dy)
    nx[i], ny[i] = -dy / len, dx / len
  end
  local out = { { pts[1][1] + d * nx[1], pts[1][2] + d * ny[1] } }
  for i = 2, n - 1 do
    local k = d / (1 + nx[i - 1] * nx[i] + ny[i - 1] * ny[i])
    out[i] = { pts[i][1] + k * (nx[i - 1] + nx[i]), pts[i][2] + k * (ny[i - 1] + ny[i]) }
  end
  out[n] = { pts[n][1] + d * nx[n - 1], pts[n][2] + d * ny[n - 1] }
  return out
end

function D.draw(C, rng, env)
  local W, H, P = env.W, env.H, D.pal
  local xc, pitch, nt = 1.75, 0.2, 6
  local xchip = W - 4.2                       -- west edge of the chip
  local yb = 1.35                             -- the bus centerline along the foot
  local jog = 2.95                            -- where the bus turns up
  local ends = { 6.4, 9.8, 13.4, 17.0, 20.6 } -- peel heights, west trace first
  local ytop = H - 1.75                       -- head run

  local function pad(x, y)
    C.fcircle(x, y, 0.1, P.copper)
    C.fcircle(x, y, 0.036, F.paper)
  end

  for k = 0, nt - 1 do
    local d = (2.5 - k) * pitch               -- west of the bus centerline for d > 0
    local x = xc - d                          -- the trace's x on the climb
    local last = (k == nt - 1)
    local cl = { { xchip, yb }, { jog, yb }, { xc, yb + (jog - xc) } }
    if last then
      cl[#cl + 1] = { xc, ytop - 1.0 }
      cl[#cl + 1] = { xc + 1.0, ytop }
      cl[#cl + 1] = { 8.8, ytop }
    else
      cl[#cl + 1] = { xc, ends[k + 1] }
    end
    local pts = offset(cl, d)
    C.poly(pts, false)
    C.stroke(P.trace, 0.75, { join = 0, cap = 0 })
    if last then
      pad(pts[#pts][1], pts[#pts][2])
      C.text(pts[#pts][1] + 0.22, pts[#pts][2], "TP1", { size = 3.4, col = F.grey, anchor = "w" })
    else
      local e = pts[#pts]
      local j = 0.32
      C.line(e[1], e[2], e[1] - j, e[2] + j, P.trace, 0.75, { cap = 0 })
      pad(e[1] - j, e[2] + j)
    end
    -- the pin of this trace on the chip
    C.frect(xchip - 0.05, yb - d - 0.035, 0.12, 0.07, P.copper)
  end

  -- the chip: a hairline outline, pin stubs on both sides, pin 1 marked
  local cx0, cx1, cy0, cy1 = xchip, W - 1.9, yb - 0.9, yb + 0.9
  C.srect(cx0 + 0.07, cy0, cx1 - cx0 - 0.07, cy1 - cy0, F.ink, 0.6)
  for k = 0, nt - 1 do
    local y = yb + (2.5 - k) * pitch
    C.line(cx1, y, cx1 + 0.13, y, F.ink, 0.6)
  end
  C.fcircle(cx0 + 0.3, cy1 - 0.2, 0.035, F.ink)
  C.text((cx0 + cx1) / 2 + 0.05, yb, "U1", { size = 4.4, col = F.ink, anchor = "c" })
  C.text(6.8, yb - 0.72, "BUS 6 X 0.2 MM", { size = 3.4, col = F.grey, anchor = "w" })
end

return D
