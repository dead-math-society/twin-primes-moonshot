-- deadmath_marginalia.lua: same-family yet visually distinct cellular-automata
-- marginalia for the Dead Math Society research paper class.
--
-- Contrast with Cypher Stack security reports:
--   - Cypher Stack uses teal left-edge Rule-150 climbing pyramids and a dense
--     12-row teal footer across the bottom edge.
--   - Dead Math Society uses an outer-margin (right edge) stepped ossuary
--     lattice (Rule 105 / Rule 90) with generous vertical breathing room,
--     understated corner registration friezes, and vertical CA accent spines
--     beside theorem/proposition/definition/leanbox environments in oxblood
--     maroon, cool bone-slate, marigold gold, and (for leanbox) cyan/magenta.

local SHA = require("deadmath_sha256")
local ART = require("deadmath_firstpage_art")
local A = require("sexy_ca")
local F = require("sexy_frame")
local ink = require("sexy_ink")
local hex = ink.hex

local M = {}

local BP = 72.0 / 2.54
local SP_TO_CM = 2.54 / (72.27 * 65536.0)
local fmt, floor, max, min = string.format, math.floor, math.max, math.min
local concat = table.concat

local PAL = {
  oxblood  = { hex("#581022"), hex("#781830"), hex("#992640") },
  slate    = { hex("#888178"), hex("#a9a299"), hex("#c7c0b6") },
  bone     = { hex("#e4dfd5"), hex("#d6d0c6") },
  marigold = { hex("#eab308"), hex("#f59e0b"), hex("#d97706") },
  obsidian = { hex("#231c24"), hex("#3a313d") },
  cyan     = { hex("#00d4d8"), hex("#06b6d4"), hex("#22d3ee") },
  magenta  = { hex("#d946ef"), hex("#e11d98"), hex("#f43f5e") },
}

local function emit_batch()
  local buckets, order = {}, {}
  local function rect(x_cm, y_cm, w_cm, h_cm, col)
    local key = fmt("%.3f %.3f %.3f", col[1], col[2], col[3])
    local b = buckets[key]
    if not b then
      b = {}
      buckets[key] = b
      order[#order + 1] = key
    end
    b[#b + 1] = fmt("%.2f %.2f %.2f %.2f re", x_cm * BP, y_cm * BP, w_cm * BP, h_cm * BP)
  end
  local function flush(clip_w, clip_h)
    local parts = {}
    if clip_w and clip_h then
      parts[#parts + 1] = fmt("q 0 0 %.2f %.2f re W n", clip_w * BP, clip_h * BP)
    else
      parts[#parts + 1] = "q"
    end
    for _, key in ipairs(order) do
      parts[#parts + 1] = key .. " rg"
      parts[#parts + 1] = concat(buckets[key], " ") .. " f"
    end
    parts[#parts + 1] = "Q"
    local n = node.new("whatsit", "pdf_literal")
    n.mode = 0
    n.data = concat(parts, "\n")
    node.write(n)
  end
  return { rect = rect, flush = flush }
end

-- Draw an L-shaped square-cell CA corner registration frieze.
-- corner: "tl", "bl", "tr", "br"
local function draw_corner_frieze(B, x_corner, y_corner, sx, sy, arm_cells, pitch, seed, alpha)
  local rng = ink.rng(seed)
  local first = {}
  for i = 1, arm_cells do first[i] = rng.chance(0.45) and 1 or 0 end
  first[1] = 1
  local g = A.evolve(105, arm_cells, 3, first)
  local fill = pitch * 0.78

  for k = 1, arm_cells do
    local fade = 1.0 - (k - 1) / arm_cells
    local a = alpha * (0.28 + 0.72 * fade * fade)
    for d = 1, 2 do
      -- Horizontal arm.
      if g[d][k] == 1 and (d == 1 or k <= arm_cells - 3) then
        local col
        if k == 1 and d == 1 then
          col = PAL.marigold[1]
        elseif d == 1 then
          col = PAL.oxblood[(k % 3) + 1]
        else
          col = PAL.slate[(k % 3) + 1]
        end
        local px = x_corner + sx * (k - 1) * pitch - (sx < 0 and fill or 0)
        local py = y_corner + sy * (d - 1) * pitch - (sy < 0 and fill or 0)
        B.rect(px, py, fill, fill, F.tint(col, a))
      end
      -- Vertical arm (skip shared corner cell k = 1, d = 1).
      if not (k == 1 and d == 1) and g[d + 1][k] == 1 and (d == 1 or k <= arm_cells - 3) then
        local col = (d == 1) and PAL.oxblood[((k + 1) % 3) + 1] or PAL.slate[((k + 1) % 3) + 1]
        local px = x_corner + sx * (d - 1) * pitch - (sx < 0 and fill or 0)
        local py = y_corner + sy * (k - 1) * pitch - (sy < 0 and fill or 0)
        B.rect(px, py, fill, fill, F.tint(col, a))
      end
    end
  end
end

-- Draw a stepped right-edge ossuary/catacomb CA frieze running vertically in the outer margin.
-- Safely confined to [W - x_inset - depth * pitch, W - x_inset].
local function draw_right_frieze(B, W, H, opt)
  local pitch = opt.pitch or 0.145
  local depth = opt.depth or 6
  local x_right = W - (opt.x_inset or 0.42)
  local y_bot = opt.y_bot or 2.4
  local y_top = opt.y_top or (H - 2.3)
  local rows = floor((y_top - y_bot) / pitch)
  if rows < 12 then return end

  local rng = ink.rng(opt.seed)
  local rules = { 105, 90, 150, 73 }
  local rule = rules[(opt.seed % #rules) + 1]

  -- Build architectural stepped bays: 3 or 4 active vertical bands with quiet gaps.
  local n_bays = opt.bays or 4
  local bay_mask = {}
  for k = 1, rows do bay_mask[k] = false end
  for b = 1, n_bays do
    local center = floor((b - 0.5) / n_bays * rows + rng.sym(rows * 0.04))
    local half_len = floor((rows / n_bays) * rng.range(0.24, 0.34))
    for k = max(2, center - half_len), min(rows - 1, center + half_len) do
      bay_mask[k] = true
    end
  end

  local first = {}
  for k = 1, rows do
    first[k] = (bay_mask[k] and rng.chance(0.24)) and 1 or 0
  end
  -- Ensure at least a few crisp anchor seeds per bay.
  for b = 1, n_bays do
    local c = max(3, min(rows - 2, floor((b - 0.5) / n_bays * rows)))
    first[c] = 1
  end

  local g = A.evolve(rule, rows, depth, first, {
    gate = function(k, r)
      if not bay_mask[k] then return false end
      -- Taper inward depth cleanly near bay boundaries for stepped catacomb profile.
      local near_edge = (not bay_mask[max(1, k - r)]) or (not bay_mask[min(rows, k + r)])
      return not near_edge
    end,
  })

  local fill = pitch * 0.78
  local max_alpha = opt.alpha or 0.62

  for r = 1, depth do
    local dist = r - 1 -- 0 at outer right edge, increasing inward toward text
    local edge_fade = (1.0 - dist / (depth + 0.4)) ^ 0.85
    for k = 1, rows do
      if g[r][k] == 1 then
        -- Vertical gentle dissolve near page top and bottom.
        local t = (k - 1) / (rows - 1)
        local v_fade = min(F.step(0.0, 0.08, t), F.step(0.0, 0.08, 1.0 - t))
        local a = max_alpha * (0.25 + 0.75 * edge_fade) * (0.35 + 0.65 * v_fade)

        local px = x_right - (dist + 1) * pitch
        local py = y_bot + (k - 1) * pitch

        -- Choose Dead Math Society color: oxblood core, bone-slate body, sparse marigold spark.
        local roll = rng.u()
        local col
        if roll < 0.08 and dist <= 2 then
          col = PAL.marigold[(k % 3) + 1]
          a = min(0.88, a * 1.25)
        elseif dist <= 1 or roll < 0.48 then
          col = PAL.oxblood[((k + r) % 3) + 1]
        else
          col = PAL.slate[((k + r) % 3) + 1]
        end

        B.rect(px, py, fill, fill, F.tint(col, a))
      end
    end
  end
end

-- First-page background frame: right-edge ossuary frieze, understated left-corner
-- registration brackets, and a subtle lower-right 3-row plinth.
function M.draw_firstpage_frame(pw_sp, ph_sp)
  local W, H = pw_sp * SP_TO_CM, ph_sp * SP_TO_CM
  local h = ART.current_hash()
  local B = emit_batch()

  local s_right = SHA.hash32(h, 0x71000001)
  local s_tl    = SHA.hash32(h, 0x71000002)
  local s_bl    = SHA.hash32(h, 0x71000003)
  local s_plinth = SHA.hash32(h, 0x71000004)

  -- Right-edge stepped ossuary frieze (kept comfortably in the 28 mm right margin).
  draw_right_frieze(B, W, H, {
    seed = s_right,
    pitch = 0.145,
    depth = 6,
    x_inset = 0.42,
    y_bot = 2.3,
    y_top = H - 2.2,
    bays = 4,
    alpha = 0.66,
  })

  -- Top-left and bottom-left understated corner registration friezes.
  draw_corner_frieze(B, 0.55, H - 0.55, 1, -1, 12, 0.14, s_tl, 0.56)
  draw_corner_frieze(B, 0.55, 0.55,     1,  1, 12, 0.14, s_bl, 0.52)

  -- Subtle lower-right 3-row x 20-col micro-plinth (distinct from a full-width foot).
  do
    local rng = ink.rng(s_plinth)
    local cols, rows, pitch = 20, 3, 0.14
    local first = {}
    for i = 1, cols do first[i] = rng.chance(0.42) and 1 or 0 end
    first[cols] = 1
    local g = A.evolve(90, cols, rows, first)
    local x_end = W - 0.42
    local y0 = 0.55
    local fill = pitch * 0.78
    for r = 1, rows do
      for c = 1, cols do
        if g[r][c] == 1 then
          local t = (c - 1) / (cols - 1) -- 0 at left fade, 1 at right corner
          local a = 0.55 * (0.18 + 0.82 * t * t) * (1.0 - 0.22 * (r - 1))
          local col = (c == cols and r == 1) and PAL.marigold[1]
            or ((r == 1) and PAL.oxblood[(c % 3) + 1] or PAL.slate[(c % 3) + 1])
          B.rect(x_end - (cols - c + 1) * pitch, y0 + (r - 1) * pitch, fill, fill, F.tint(col, a))
        end
      end
    end
  end

  B.flush(W, H)
end

-- Interior pages (page >= 2): serene outer-margin stepped frieze + micro-corner marks.
function M.draw_interior_page(page_num, pw_sp, ph_sp)
  local W, H = pw_sp * SP_TO_CM, ph_sp * SP_TO_CM
  local h = ART.current_hash()
  local B = emit_batch()

  local p = tonumber(page_num) or 2
  local s_right = SHA.hash32(h, (0x72000000 + p * 7919) & 0xffffffff)
  local s_tr    = SHA.hash32(h, (0x73000000 + p * 6131) & 0xffffffff)
  local s_bl    = SHA.hash32(h, (0x74000000 + p * 4999) & 0xffffffff)

  draw_right_frieze(B, W, H, {
    seed = s_right,
    pitch = 0.14,
    depth = 5,
    x_inset = 0.44,
    y_bot = 2.5,
    y_top = H - 2.4,
    bays = 3,
    alpha = 0.46,
  })

  -- Crisp tiny registration ticks at top-right and bottom-left corners.
  draw_corner_frieze(B, W - 0.52, H - 0.52, -1, -1, 6, 0.13, s_tr, 0.36)
  draw_corner_frieze(B, 0.52,     0.52,      1,  1, 6, 0.13, s_bl, 0.34)

  B.flush(W, H)
end

-- Vertical cellular-automata accent bar along the left spine of theorem / definition /
-- conjecture / leanbox environments. Called inside a tcolorbox underlay/overlay.
-- width_cm, height_cm: dimensions of the left accent strip.
function M.draw_box_bar(width_sp, height_sp, kind, seq_num)
  local W = width_sp * SP_TO_CM
  local H = height_sp * SP_TO_CM
  if W <= 0.02 or H <= 0.05 then return end

  local h = ART.current_hash()
  local salt_map = {
    theorem    = 0x81000000,
    definition = 0x82000000,
    conjecture = 0x83000000,
    leanbox    = 0x84000000,
  }
  local base_salt = salt_map[kind] or 0x85000000
  local seed = SHA.hash32(h, (base_salt + (tonumber(seq_num) or 1) * 2654435761) & 0xffffffff)
  local rng = ink.rng(seed)

  local cols = 3
  local pitch = W / cols
  local rows = max(3, floor(H / pitch))
  local y_off = (H - rows * pitch) * 0.5
  local fill = pitch * 0.82
  local pad = (pitch - fill) * 0.5

  local first = {}
  for c = 1, cols do first[c] = rng.chance(0.55) and 1 or 0 end
  first[1] = 1
  local rule = (kind == "leanbox") and 90 or ((kind == "definition") and 150 or 105)
  local g = A.evolve(rule, cols, rows, first, {
    inject = function(r, row)
      -- Keep the outer spine lively so tall theorem boxes never go blank.
      if row[1] == 0 and row[2] == 0 and row[3] == 0 then
        row[(r % cols) + 1] = 1
      elseif rng.chance(0.12) then
        local c = rng.int(1, cols)
        row[c] = 1 - row[c]
      end
    end,
  })

  local B = emit_batch()
  for r = 1, rows do
    local py = y_off + (rows - r) * pitch + pad
    for c = 1, cols do
      local live = (g[r][c] == 1)
      local px = (c - 1) * pitch + pad
      local col
      if kind == "leanbox" then
        -- Echo the Cypher Stack eyeballs: obsidian spine with electric cyan & magenta cells!
        if live then
          col = rng.chance(0.52) and PAL.cyan[((r + c) % 3) + 1] or PAL.magenta[((r + c) % 3) + 1]
        elseif c == 1 then
          col = PAL.obsidian[1]
        else
          col = F.tint(PAL.obsidian[2], 0.24)
        end
      elseif kind == "definition" then
        if live then
          col = (c == 1) and PAL.oxblood[2] or PAL.slate[((r + c) % 3) + 1]
        elseif c == 1 then
          col = F.tint(PAL.slate[1], 0.55)
        else
          col = F.tint(PAL.bone[1], 0.65)
        end
      elseif kind == "conjecture" then
        if live then
          col = (c == 1 or rng.chance(0.45)) and PAL.marigold[((r + c) % 3) + 1] or PAL.oxblood[2]
        elseif c == 1 then
          col = F.tint(PAL.oxblood[3], 0.50)
        else
          col = F.tint(PAL.bone[1], 0.65)
        end
      else
        -- theorem / proposition / lemma / corollary
        if live then
          if rng.chance(0.14) then
            col = PAL.marigold[((r + c) % 2) + 1]
          else
            col = PAL.oxblood[((r + c) % 3) + 1]
          end
        elseif c == 1 then
          col = F.tint(PAL.oxblood[2], 0.45)
        else
          col = F.tint(PAL.bone[2], 0.62)
        end
      end
      B.rect(px, py, fill, fill, col)
    end
  end

  B.flush(W, H)
end

return M
