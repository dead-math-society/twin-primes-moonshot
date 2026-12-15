-- design_residual: the residual stream of a transformer, a hairline on the right edge.
-- One vertical line carries the stream from the embedding at the foot to the
-- logits at the head. Nine layers hang on it, each a single side loop through
-- a labelled box that rejoins the stream at a plus. The whole is a schematic
-- in hairlines with one orange token riding the stream. No ground, no panel.

local F = require("sexy_frame")
local hex = require("sexy_ink").hex

local D = {}
D.frame = true
D.inset = 0.6
D.desc = "Nine transformer layers as hairline side loops on a vertical residual stream along the right edge."
D.pal = { accent = hex("#e8590c"), line = hex("#1b6f8a") }

function D.draw(C, rng, env)
  local W, H, P = env.W, env.H, D.pal
  local xs = W - 0.85                          -- the stream
  local ya, yb = 1.5, H - 1.7
  local layers = 9
  local pitch = (yb - ya - 1.2) / layers
  local bw, bh = 0.56, 0.4                     -- box size
  local lx = xs - 0.66                         -- the loop's far side

  C.line(xs, ya, xs, yb, P.line, 0.7)
  C.poly({ { xs - 0.07, yb - 0.16 }, { xs, yb }, { xs + 0.07, yb - 0.16 } }, false)
  C.stroke(P.line, 0.7, { join = 0 })

  for L = 0, layers - 1 do
    local y0 = ya + 0.8 + L * pitch
    local y1 = y0 + 0.62 * pitch
    -- fork at y0, west to the loop's side, up through the box, back east to the plus at y1
    C.moveto(xs, y0) C.lineto(lx, y0) C.lineto(lx, y1) C.lineto(xs - 0.12, y1)
    C.stroke(P.line, 0.6)
    C.fcircle(xs, y0, 0.03, P.line)
    C.scircle(xs, y1, 0.12, P.line, 0.6)
    C.line(xs - 0.07, y1, xs + 0.07, y1, P.line, 0.5)
    C.line(xs, y1 - 0.07, xs, y1 + 0.07, P.line, 0.5)
    local ym = (y0 + y1) / 2
    C.frect(lx - bw / 2, ym - bh / 2, bw, bh, F.paper)
    C.srect(lx - bw / 2, ym - bh / 2, bw, bh, P.line, 0.6)
    C.text(lx, ym, string.format("L%02d", L + 1), { size = 3.2, col = F.ink, anchor = "c" })
  end

  -- the token riding the stream, and the two ends
  local yt = ya + 0.8 + 5.78 * pitch
  C.fcircle(xs, yt, 0.07, P.accent)
  C.scircle(xs, yt, 0.15, P.accent, 0.5)
  C.srect(xs - 0.3, ya - 0.34, 0.6, 0.34, P.line, 0.6)
  C.text(xs, ya - 0.17, "EMB", { size = 2.9, col = F.ink, anchor = "c" })
  C.text(xs, yb + 0.18, "LOGITS", { size = 3.0, col = F.ink, anchor = "s" })
end

return D
