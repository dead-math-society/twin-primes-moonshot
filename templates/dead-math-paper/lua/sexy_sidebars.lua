-- sexy_sidebars.lua: glue between sexy-sidebars.sty and the designs.

local ink = require("sexy_ink")
local M = { ink = ink }

local SP = 2.54 / (72.27 * 65536)             -- cm per scaled point

-- band designs paint a strip at the left edge, frame designs draw on the white page
M.designs = { "cascade", "circuit", "transformer", "neuron", "mycelium", "network", "database", "hilbert" }
M.frames = { "hilbertedge", "hilbertframe", "horizon", "traces", "fringe", "dendrite", "residual", "hypha",
  "ridge", "skyline", "cairn", "hilbertmaze", "hilbertwave", "hilbertfoot",
  "skyline-final", "skyline-varsize", "skyline-r90", "skyline-r110", "skyline-r150", "skyline-life",
  "skyline-final-2", "skyline-r247" }

local function known(name)
  for _, list in ipairs({ M.designs, M.frames }) do
    for _, d in ipairs(list) do if d == name then return true end end
  end
  return false
end

-- the width the cover leaves at the left edge when no width= is given:
-- 60 mm for a band, the module's own inset (cm) for a frame
function M.default_width(name)
  if not known(name) then return "60mm" end
  local d = require("design_" .. name)
  if d.frame then return string.format("%.1fmm", d.inset * 10) end
  return "60mm"
end

-- a stable number per design name, so one seed gives each design its own stream
local function salt(name)
  local h = 5381
  for i = 1, #name do h = (h * 33 + name:byte(i)) & 0xffffff end
  return h
end

-- w_sp, h_sp, pw_sp: band width, page height and page width in scaled points
function M.draw(name, seed, w_sp, h_sp, pw_sp)
  if not known(name) then
    tex.error("sexy-sidebars: unknown design '" .. tostring(name) .. "'",
      { "Designs: " .. table.concat(M.designs, " ") .. " " .. table.concat(M.frames, " ") })
    return
  end
  local d = require("design_" .. name)
  local W, H = w_sp * SP, h_sp * SP
  if d.frame then W = pw_sp * SP end
  local C = ink.canvas(W, H)
  C.layer(0)
  if not d.frame then C.frect(0, 0, W, H, d.pal.bg) end
  C.layer(1)
  local rng = ink.rng(seed * 7919 + salt(name))
  d.draw(C, rng, { seed = seed, W = W, H = H, hud = require("sexy_hud"), ink = ink })
  C.flush()
end

return M
