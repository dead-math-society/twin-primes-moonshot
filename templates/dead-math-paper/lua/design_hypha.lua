-- design_hypha: a fungal colony growing into the lower-right corner.
-- A spore at the corner sends out hyphae that wander, branch, and stop where
-- they meet another hypha, which is how a mycelium closes into a network.
-- The colony is strong at the corner and thins to the paper. Violet hairlines
-- on white, with a few pale growth contours. No ground, no panel.

local F = require("sexy_frame")
local hex = require("sexy_ink").hex
local sin, cos, atan, sqrt, pi, floor, max, min = math.sin, math.cos, math.atan, math.sqrt, math.pi, math.floor, math.max, math.min

local D = {}
D.frame = true
D.inset = 0.6
D.desc = "A hyphal colony from a spore in the lower-right corner, branching and fusing, thinning to the paper."
D.pal = { hypha = hex("#5e3a9c"), spore = hex("#d6336c") }

function D.draw(C, rng, env)
  local W, H, P = env.W, env.H, D.pal
  local ox, oy = W - 1.0, 1.0
  local rx, ry = 12.5, 8.0                    -- colony reach along the foot and up the edge
  local cell = 0.1
  local owner = {}                            -- spatial hash: cell -> hypha id
  local parent = {}
  local function key(x, y) return floor(x / cell) * 100003 + floor(y / cell) end
  local function dist01(x, y) return sqrt(((x - ox) / rx) ^ 2 + ((y - oy) / ry) ^ 2) end

  -- growth contours, drawn first so the hyphae lie over them
  for _, f in ipairs({ 0.35, 0.65, 0.95 }) do
    for k = 0, 59 do
      local a0, a1 = pi / 2 + (pi / 2) * k / 60, pi / 2 + (pi / 2) * (k + 0.55) / 60
      C.moveto(ox + f * rx * cos(a0), oy + f * ry * sin(a0))
      C.lineto(ox + f * rx * cos(a1), oy + f * ry * sin(a1))
      C.stroke(F.tint(P.hypha, 0.14), 0.35)
    end
  end

  local tips, nid, steps = {}, 0, 0
  local function newtip(x, y, ang, par, w)
    nid = nid + 1
    parent[nid] = par
    tips[#tips + 1] = { x = x, y = y, ang = ang, id = nid, par = par, w = w, age = 0 }
  end
  for k = 1, 9 do
    newtip(ox - 0.05, oy + 0.05, pi / 2 + (pi / 2) * (k - 0.5) / 9 + rng.sym(0.12), 0, 1.0)
  end

  local step = 0.07
  local junctions = {}
  while #tips > 0 and steps < 18000 do
    local t = table.remove(tips)
    local alive = true
    local nb = 0
    while alive do
      steps = steps + 1
      t.age = t.age + 1
      local out = atan(t.y - oy, t.x - ox)
      t.ang = t.ang + rng.sym(0.2) + 0.03 * sin(out - t.ang)
      local nx, ny = t.x + step * cos(t.ang), t.y + step * sin(t.ang)
      local d = dist01(nx, ny)
      if d > 1 - 0.12 * rng.u() or nx < 0.5 or ny < 0.5 or nx > W - 0.5 or ny > H - 0.5 then break end
      local o = owner[key(nx, ny)]
      if o and o ~= t.id and o ~= t.par and parent[o] ~= t.id and t.age > 6 then
        C.line(t.x, t.y, nx, ny, F.tint(P.hypha, 0.5), 0.3, { cap = 1 })
        junctions[#junctions + 1] = { nx, ny }
        break
      end
      owner[key(nx, ny)] = t.id
      local a = (1 - d) ^ 0.8
      C.line(t.x, t.y, nx, ny, F.tint(P.hypha, 0.25 + 0.7 * a), 0.3 + 0.45 * a * t.w, { cap = 1 })
      t.x, t.y = nx, ny
      if rng.chance(0.03 * (0.4 + 1.2 * (1 - d))) and #tips < 300 and nb < 14 then
        nb = nb + 1
        local side = rng.chance(0.5) and 1 or -1
        newtip(nx, ny, t.ang + side * rng.range(0.5, 1.1), t.id, t.w * 0.8)
      end
      if rng.chance(0.0012) then break end
      if steps >= 18000 then break end
    end
  end

  for _, j in ipairs(junctions) do C.fcircle(j[1], j[2], 0.028, F.tint(P.hypha, 0.75)) end
  C.fcircle(ox, oy, 0.1, P.spore)
  C.scircle(ox, oy, 0.2, P.spore, 0.45)
  C.text(ox - 0.4, oy - 0.38, string.format("%d HYPHAE  %d FUSIONS", nid, #junctions), { size = 3.4, col = F.grey, anchor = "se" })
end

return D
