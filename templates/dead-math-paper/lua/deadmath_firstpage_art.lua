-- deadmath_firstpage_art.lua: high-resolution cellular-automata sugar-skull
-- emblem with two miniature Cypher Stack logo eyeballs, driven deterministically
-- by the manuscript's SHA-256 digest. When lua/deadmath_exported_preset.lua exists,
-- the emblem is that design, drawn by deadmath_ornate.lua from the same digest.

local SHA = require("deadmath_sha256")
local SKULL = require("deadmath_skull_mask")
local A = require("sexy_ca")
local F = require("sexy_frame")
local ink = require("sexy_ink")
local hex = ink.hex

local M = {}

local BP = 72.0 / 2.54
local fmt = string.format
local concat = table.concat

-- Palettes: rich maroons, warm whites/bone-ash grays, marigold golds,
-- deep obsidian orbital ring, and glowing cyan/magenta Cypher Stack eyeballs.
M.PAL = {
  maroons = {
    hex("#581022"),
    hex("#781830"),
    hex("#992640"),
  },
  maroon_dark = hex("#3f0b19"),
  bones = {
    hex("#f6f3ec"),
    hex("#e4dfd5"),
    hex("#c2bbb0"),
    hex("#888178"),
  },
  golds = {
    hex("#eab308"),
    hex("#f59e0b"),
    hex("#fde047"),
  },
  obsidian = {
    hex("#18141a"),
    hex("#231c24"),
    hex("#2d222e"),
  },
  cyans = {
    hex("#00d4d8"),
    hex("#06b6d4"),
    hex("#22d3ee"),
    hex("#67e8f9"),
  },
  magentas = {
    hex("#d946ef"),
    hex("#e11d98"),
    hex("#f43f5e"),
    hex("#f0abfc"),
  },
}

-- Active manuscript digest state shared across first-page art and marginalia.
M.state = {
  hash = nil,
  source = nil,
  stats = nil,
}

function M.init(opt)
  opt = opt or {}
  local h, src = SHA.resolve(opt.hash or "auto", opt.source_file)
  M.state.hash = h
  M.state.source = src
  return h, src
end

function M.current_hash()
  if not M.state.hash then M.init() end
  return M.state.hash
end

-- Build a boolean mask over 1..N x 1..N where zone matches predicate pred(z).
local function make_mask(zones, N, pred)
  local m = {}
  for j = 1, N do
    local row = {}
    local zrow = zones[j]
    for i = 1, N do
      row[i] = pred(zrow[i]) and true or false
    end
    m[j] = row
  end
  return m
end

-- Quadtree over BONE cells: merges uniform calm bone regions up to maxleaf (4),
-- while keeping CA-active and detail-adjacent cells crisp (1 or 2).
local function bone_quadtree(zones, ca1, ca2, N, quad_rng)
  local leaves = {}
  local BONE = SKULL.BONE

  local function split(x, y, s)
    local count_bone = 0
    local sum1, sum2 = 0, 0
    for j = y, y + s - 1 do
      local zr = zones[j]
      local r1 = ca1[j]
      local r2 = ca2[j]
      for i = x, x + s - 1 do
        if zr[i] == BONE then
          count_bone = count_bone + 1
          sum1 = sum1 + r1[i]
          sum2 = sum2 + r2[i]
        end
      end
    end
    if count_bone == 0 then return end
    local area = s * s
    if s == 1 then
      leaves[#leaves + 1] = {
        x = x, y = y, s = 1,
        v1 = sum1, v2 = sum2,
      }
      return
    end
    if count_bone == area and s <= 4 then
      local density1 = sum1 / area
      local density2 = sum2 / area
      -- Allow 4x4 bone plates in calm broad cranium pockets, and 2x2 tiles
      -- wherever local CA state is coherent, giving unmistakable quadtree texture.
      local calm = (density1 <= 0.38 and density2 <= 0.45)
      local live_cluster = (density1 >= 0.62)
      if s == 4 and calm and quad_rng.chance(0.84) then
        leaves[#leaves + 1] = { x = x, y = y, s = 4, v1 = 0, v2 = (density2 >= 0.28) and 1 or 0 }
        return
      elseif s == 2 and (calm or live_cluster) and quad_rng.chance(0.82) then
        leaves[#leaves + 1] = {
          x = x, y = y, s = 2,
          v1 = (density1 >= 0.50) and 1 or 0,
          v2 = (density2 >= 0.45) and 1 or 0,
        }
        return
      end
    end
    local h = s // 2
    split(x, y, h)
    split(x + h, y, h)
    split(x, y + h, h)
    split(x + h, y + h, h)
  end

  split(1, 1, N)
  return leaves
end

-- Generate an independent 26 x 26 cyan/magenta CA grid for one Cypher Stack eyeball.
-- Low nucleation produces bold, recognizable cyan and magenta CA bands/triangles
-- that visibly reorganize whenever a single byte of the manuscript changes.
local function eye_ca_field(eye_zone_id, zones, N, seed)
  local mask = make_mask(zones, N, function(z) return z == eye_zone_id end)
  local rng = ink.rng(seed)
  local rules = { 90, 150, 105, 110 }
  local dirs = { "down", "up", "left", "right" }
  local r1 = rules[(seed % #rules) + 1]
  local d1 = dirs[((seed >> 3) % #dirs) + 1]
  local r2 = rules[((seed >> 6) % #rules) + 1]
  local d2 = dirs[((seed >> 9) % #dirs) + 1]

  local f1 = A.field(r1, mask, d1, 0.55, 0.03, rng)
  local f2 = A.field(r2, mask, d2, 0.48, 0.04, rng)
  -- One Moore-neighborhood majority smoothing pass creates crisp crystalline CA facets.
  local smooth = A.life(f1, mask, "5678", "45678")
  return smooth, f2, rng
end

-- Compact PDF rectangle batcher grouped by RGB color for crisp sub-bp precision.
local function new_batch()
  local buckets = {}
  local order = {}
  local count = 0

  local function add(x_cm, y_cm, w_cm, h_cm, col)
    local key = fmt("%.3f %.3f %.3f", col[1], col[2], col[3])
    local b = buckets[key]
    if not b then
      b = {}
      buckets[key] = b
      order[#order + 1] = key
    end
    b[#b + 1] = fmt("%.2f %.2f %.2f %.2f re", x_cm * BP, y_cm * BP, w_cm * BP, h_cm * BP)
    count = count + 1
  end

  local function serialize(clip_w_cm, clip_h_cm)
    local parts = {}
    if clip_w_cm and clip_h_cm then
      parts[#parts + 1] = fmt("q 0 0 %.2f %.2f re W n", clip_w_cm * BP, clip_h_cm * BP)
    else
      parts[#parts + 1] = "q"
    end
    for _, key in ipairs(order) do
      parts[#parts + 1] = key .. " rg"
      parts[#parts + 1] = concat(buckets[key], " ") .. " f"
    end
    parts[#parts + 1] = "Q"
    return concat(parts, "\n"), count
  end

  return { add = add, serialize = serialize }
end

-- The exported design, or nil when none is installed. A design that is present but
-- broken is an error, never a quiet return to the default skull.
local exported
local function exported_design()
  if exported == nil then
    local ok, got = pcall(require, "deadmath_exported_preset")
    if ok and type(got) == "table" and got.format == 1 then
      exported = got
    elseif not ok and tostring(got):find("module 'deadmath_exported_preset' not found", 1, true) then
      exported = false
    else
      error("deadmath_exported_preset.lua is present but unusable: " .. tostring(got))
    end
  end
  return exported or nil
end

local function log_emblem(text)
  if texio then texio.write_nl("log", "[deadmath-paper] emblem: " .. text) end
end

-- The exported design in the box [x0, x0 + side_cm] x [y0, y0 + side_cm].
local function build_exported_pdf(design, x0, y0, side_cm, h)
  local g = require("deadmath_ornate").grow(design, h)
  local batch, cell, inks = new_batch(), side_cm / g.n, {}
  for i, ramp in ipairs(design.inks) do
    inks[i] = { hex(ramp[1]), hex(ramp[2]), hex(ramp[3]) }
  end
  local gap = cell * (1 - design.params.fill)
  for _, q in ipairs(g.cells) do
    local w = q.s * cell - gap
    batch.add(x0 + q.x * cell + gap / 2, y0 + (g.n - q.y - q.s) * cell + gap / 2, w, w, inks[q.c + 1][q.h + 1])
  end
  local pdf_data, total = batch.serialize(nil, nil)
  M.state.stats = { hash = h, design = design.name, total_rects = total, hist = g.hist, checksum = g.checksum }
  log_emblem(fmt("exported design %s, %d cells, 1x1 %d, 2x2 %d, 4x4 %d, 8x8 %d, checksum %s",
    design.name, total, g.hist[1], g.hist[2], g.hist[4], g.hist[8], g.checksum))
  return pdf_data
end

-- Build all PDF operators for the Sugar Skull emblem drawn in a square box
-- [x0, x0 + side_cm] x [y0, y0 + side_cm].
function M.build_skull_pdf(x0, y0, side_cm, hash_hex)
  local h = hash_hex or M.current_hash()
  local design = exported_design()
  if design then return build_exported_pdf(design, x0, y0, side_cm, h) end
  log_emblem("default skull")
  local sk = SKULL.build()
  local N = sk.N
  local zones = sk.zones
  local pal = M.PAL

  -- Independent seeds derived from the manuscript SHA-256 digest.
  local s_bone1 = SHA.hash32(h, 0x13579bdf)
  local s_bone2 = SHA.hash32(h, 0x2468ace1)
  local s_quad  = SHA.hash32(h, 0x369cf258)
  local s_orn   = SHA.hash32(h, 0x48b13579)
  local s_eyeL  = SHA.hash32(h, 0x5a7e91c3)
  local s_eyeR  = SHA.hash32(h, 0x6c24a8f1)
  local s_teeth = SHA.hash32(h, 0x7e41d0b7)

  -- Bone CA fields: two complementary elementary rules + directions chosen by hash.
  local bone_mask = make_mask(zones, N, function(z) return z == SKULL.BONE end)
  local rules = { 90, 105, 150, 110, 73 }
  local dirs = { "down", "up", "left", "right" }
  local b_rule1 = rules[(s_bone1 % #rules) + 1]
  local b_dir1  = dirs[((s_bone1 >> 4) % #dirs) + 1]
  local b_rule2 = rules[(s_bone2 % #rules) + 1]
  local b_dir2  = dirs[((s_bone2 >> 4) % #dirs) + 1]

  local rng_b1 = ink.rng(s_bone1)
  local rng_b2 = ink.rng(s_bone2)
  local ca_bone1 = A.field(b_rule1, bone_mask, b_dir1, 0.42, 0.035, rng_b1)
  local ca_bone2 = A.field(b_rule2, bone_mask, b_dir2, 0.36, 0.030, rng_b2)

  -- Ornament CA field over crown, filigree, and eye petals.
  local orn_mask = make_mask(zones, N, function(z)
    return z == SKULL.CROWN or z == SKULL.FILIGREE or z == SKULL.EYE_PETAL
  end)
  local rng_orn = ink.rng(s_orn)
  local orn_rule = rules[(s_orn % #rules) + 1]
  local orn_dir  = dirs[((s_orn >> 5) % #dirs) + 1]
  local ca_orn = A.field(orn_rule, orn_mask, orn_dir, 0.65, 0.08, rng_orn)

  -- Independent cyan/magenta CA fields for left and right Cypher Stack eyeballs.
  local eyeL1, eyeL2, rng_eL = eye_ca_field(SKULL.EYE_LEFT, zones, N, s_eyeL)
  local eyeR1, eyeR2, rng_eR = eye_ca_field(SKULL.EYE_RIGHT, zones, N, s_eyeR)

  local rng_quad = ink.rng(s_quad)
  local rng_teeth = ink.rng(s_teeth)
  local batch = new_batch()

  local cell = side_cm / N
  local gap_std = cell * 0.14
  local gap_tight = cell * 0.06

  -- 1. Variable-size quadtree cells across the broad bone cranium, cheeks, and jaw.
  local leaves = bone_quadtree(zones, ca_bone1, ca_bone2, N, rng_quad)
  local bone_drawn = 0
  for _, q in ipairs(leaves) do
    local cx = x0 + (q.x - 1) * cell
    local cy = y0 + (q.y - 1) * cell
    local w = q.s * cell - gap_std
    local col
    if q.s == 4 then
      -- Broad cranium/cheek quadtree plates in luminous warm bone & ivory.
      col = (q.v2 == 1) and pal.bones[2] or pal.bones[1]
    elseif q.s == 2 then
      if q.v1 == 1 and q.v2 == 1 then
        col = rng_quad.chance(0.24) and pal.golds[1] or pal.maroons[2]
      elseif q.v1 == 1 then
        col = rng_quad.chance(0.55) and pal.maroons[3] or pal.bones[3]
      elseif q.v2 == 1 then
        col = pal.bones[3]
      else
        col = rng_quad.chance(0.58) and pal.bones[1] or pal.bones[2]
      end
    else
      -- Fine 1 x 1 bone CA cells along ridges and active trajectories.
      if q.v1 == 1 and q.v2 == 1 then
        col = rng_quad.chance(0.28) and pal.golds[2] or pal.maroons[1]
      elseif q.v1 == 1 then
        col = rng_quad.chance(0.62) and pal.maroons[2] or pal.maroons[3]
      elseif q.v2 == 1 then
        col = rng_quad.chance(0.45) and pal.bones[4] or pal.bones[3]
      else
        col = rng_quad.chance(0.55) and pal.bones[1] or pal.bones[2]
      end
    end
    batch.add(cx, cy, w, w, col)
    bone_drawn = bone_drawn + 1
  end

  -- 2. Crisp fine 1 x 1 cells for rim, crown, filigree, eye petals, obsidian sockets,
  --    two Cypher Stack eyeballs, inverted-heart nose, teeth, and tooth gaps.
  local eye_cells_L, eye_cells_R = 0, 0
  for j = 1, N do
    local zrow = zones[j]
    local orow = ca_orn[j]
    local eL1r, eL2r = eyeL1[j], eyeL2[j]
    local eR1r, eR2r = eyeR1[j], eyeR2[j]
    local cy = y0 + (j - 1) * cell
    for i = 1, N do
      local z = zrow[i]
      if z > SKULL.BONE then
        local cx = x0 + (i - 1) * cell
        local col
        local g = gap_std

        if z == SKULL.RIM then
          -- Sharp deep-oxblood outer contour framing the bone skull on white paper.
          g = gap_tight
          local idx = ((i * 7 + j * 13 + s_bone1) % 5)
          if idx == 0 then
            col = pal.maroon_dark
          elseif idx <= 2 then
            col = pal.maroons[1]
          else
            col = pal.maroons[2]
          end

        elseif z == SKULL.CROWN then
          -- Forehead floral rosette and brow scallops in rich maroons & marigold golds.
          local dx, dy = (i - 64.5) / 64.0, (j - 64.5) / 64.0 - 0.57
          local fr = math.sqrt(dx * dx + dy * dy)
          if fr < 0.062 then
            -- Luminous marigold gold center of forehead medallion.
            col = (orow[i] == 1) and pal.golds[3] or pal.golds[2]
          elseif orow[i] == 1 then
            col = rng_orn.chance(0.58) and pal.golds[1] or pal.golds[2]
          else
            col = rng_orn.chance(0.55) and pal.maroons[1] or pal.maroons[2]
          end

        elseif z == SKULL.FILIGREE then
          -- Cheek scrolls, temple flourishes, and chin ornament.
          if orow[i] == 1 then
            col = rng_orn.chance(0.62) and pal.golds[2] or pal.golds[3]
          else
            col = rng_orn.chance(0.60) and pal.maroons[2] or pal.maroons[3]
          end

        elseif z == SKULL.EYE_PETAL then
          -- Scalloped calavera petals ringing each obsidian eye socket.
          if orow[i] == 1 then
            col = rng_orn.chance(0.65) and pal.golds[1] or pal.golds[3]
          else
            col = rng_orn.chance(0.65) and pal.maroons[2] or pal.maroons[1]
          end

        elseif z == SKULL.ORBITAL_RING then
          -- Solid 3-cell-wide dark obsidian/charcoal orbital ring preventing color bleed.
          g = -cell * 0.04
          local k = ((i * 11 + j * 17 + s_eyeL) % 3) + 1
          col = pal.obsidian[k == 3 and 2 or k]

        elseif z == SKULL.EYE_BG then
          -- Velvety dark eye socket cavity behind the glowing Cypher Stack eyeball.
          g = -cell * 0.04
          col = (((i + j) % 2) == 0) and pal.obsidian[1] or pal.obsidian[2]

        elseif z == SKULL.EYE_LEFT then
          -- Left miniature Cypher Stack eyeball: electric cyan + vivid magenta CA!
          g = gap_tight * 0.6
          local v1, v2 = eL1r[i], eL2r[i]
          local flip = (s_eyeL & 1)
          local is_mag = (v1 ~ flip) == 1
          local shade = ((v2 * 2 + ((i + j) % 2)) % 4) + 1
          col = is_mag and pal.magentas[shade] or pal.cyans[shade]
          eye_cells_L = eye_cells_L + 1

        elseif z == SKULL.EYE_RIGHT then
          -- Right miniature Cypher Stack eyeball: independent electric cyan + magenta CA!
          g = gap_tight * 0.6
          local v1, v2 = eR1r[i], eR2r[i]
          local flip = (s_eyeR & 1)
          local is_cyan = (v1 ~ flip) == 1
          local shade = ((v2 * 2 + ((i - j) % 2)) % 4) + 1
          col = is_cyan and pal.cyans[shade] or pal.magentas[shade]
          eye_cells_R = eye_cells_R + 1

        elseif z == SKULL.NOSE then
          -- Dark inverted-heart nasal cavity.
          g = -cell * 0.04
          col = (((i * 3 + j * 5) % 4) == 0) and pal.maroon_dark or pal.obsidian[1]

        elseif z == SKULL.TOOTH_GAP then
          -- Crisp dark tooth dividers and mouth frame.
          g = -cell * 0.04
          col = (((i + j) % 3) == 0) and pal.maroon_dark or pal.obsidian[1]

        elseif z == SKULL.TEETH then
          -- Crisp ivory/bone teeth with subtle hash-driven bone texture and gold glint.
          local r = rng_teeth.u()
          if r < 0.06 then
            col = pal.golds[3]
          elseif r < 0.32 then
            col = pal.bones[2]
          else
            col = pal.bones[1]
          end
        end

        if col then
          batch.add(cx, cy, cell - g, cell - g, col)
        end
      end
    end
  end

  local pdf_data, total_rects = batch.serialize(nil, nil)
  M.state.stats = {
    hash = h,
    bone_leaves = bone_drawn,
    eye_left_cells = eye_cells_L,
    eye_right_cells = eye_cells_R,
    total_rects = total_rects,
    rules = { b_rule1, b_rule2, orn_rule },
  }
  return pdf_data
end

-- Emit the Sugar Skull emblem directly into the current TeX box of size side_cm x side_cm.
function M.draw_emblem_box(side_cm, hash_opt)
  if hash_opt and hash_opt ~= "" then M.init({ hash = hash_opt }) end
  local pdf_data = M.build_skull_pdf(0.0, 0.0, side_cm, M.current_hash())
  local n = node.new("whatsit", "pdf_literal")
  n.mode = 0
  n.data = pdf_data
  node.write(n)
end

return M
