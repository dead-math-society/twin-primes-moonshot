-- deadmath_skull_mask.lua: high-resolution (128 x 128) semantic zone mask
-- for the Dead Math Society cellular-automata sugar skull with two miniature
-- Cypher Stack logos as its eyes.
--
-- Grids are indexed z[j][i] with i = 1..128 (left to right) and j = 1..128
-- (bottom to top), matching sexy_logo.lua and sexy_ink.lua coordinates.

local L = require("sexy_logo")

local M = {}
M.N = 128

-- Semantic zone constants.
M.OUTSIDE      = 0
M.BONE         = 1   -- cranium, temples, cheekbones, jaw bone (quadtree-eligible)
M.RIM          = 2   -- outer silhouette contour accent (fine cells)
M.CROWN        = 3   -- scalloped forehead crown and central floral rosette
M.FILIGREE     = 4   -- cheek scrolls, temple petals, chin ornament
M.EYE_PETAL    = 5   -- scalloped calavera petals ringing each eye socket
M.ORBITAL_RING = 6   -- 3-cell-wide dark obsidian ring around each eye socket
M.EYE_BG       = 7   -- dark obsidian socket interior behind the eye logo
M.EYE_LEFT     = 8   -- left miniature Cypher Stack logo (26 x 26)
M.EYE_RIGHT    = 9   -- right miniature Cypher Stack logo (26 x 26)
M.NOSE         = 10  -- dark inverted-heart nasal cavity
M.TEETH        = 11  -- bright sculpted upper/lower teeth
M.TOOTH_GAP    = 12  -- dark mouth border, horizontal bite line, vertical dividers

local sqrt, abs, max, min, cos, sin, atan, pi =
  math.sqrt, math.abs, math.max, math.min, math.cos, math.sin, math.atan, math.pi

-- Smooth minimum for organic anatomical SDF unions.
local function smin(a, b, k)
  local h = max(k - abs(a - b), 0.0) / k
  return min(a, b) - h * h * k * 0.25
end

-- Approximate signed distance to an axis-aligned ellipse centered at (cx, cy).
local function sd_ellipse(x, y, cx, cy, rx, ry)
  local dx = (x - cx) / rx
  local dy = (y - cy) / ry
  local r = sqrt(dx * dx + dy * dy)
  return (r - 1.0) * min(rx, ry)
end

-- Signed distance to a rounded box centered at (cx, cy) with half-extents (bx, by) and corner radius cr.
local function sd_roundbox(x, y, cx, cy, bx, by, cr)
  local qx = abs(x - cx) - bx + cr
  local qy = abs(y - cy) - by + cr
  return min(max(qx, qy), 0.0) + sqrt(max(qx, 0.0)^2 + max(qy, 0.0)^2) - cr
end

-- Signed distance to the sugar-skull outer silhouette in normalized coords u, v in [-1, 1].
-- Negative inside the skull, positive outside.
local function skull_sdf(u, v)
  local au = abs(u)

  -- Rounded cranium dome with subtle crown petal scallops near the very top.
  local d_cran = sd_ellipse(u, v, 0.0, 0.27, 0.77, 0.62)
  if v > 0.56 and au < 0.62 then
    local ang = atan(v - 0.27, u)
    local petal = 0.022 * max(0.0, cos((ang - pi * 0.5) * 10.0))
    local fade = max(0.0, min(1.0, (v - 0.56) / 0.20))
    d_cran = d_cran - petal * fade
  end

  -- Prominent sculpted cheekbones flaring symmetrically below the temples.
  local d_cheek = sd_ellipse(au, v, 0.44, -0.14, 0.30, 0.20)

  -- Contoured maxilla and jawbone narrowing gracefully toward a rounded chin.
  local jaw_taper = max(0.0, min(1.0, (-0.30 - v) / 0.58))
  local jaw_hw = 0.44 - 0.10 * jaw_taper * jaw_taper
  local d_jaw = sd_roundbox(u, v, 0.0, -0.57, jaw_hw, 0.31, 0.17)

  -- Smooth anatomical blend of cranium, cheekbones, and jaw.
  local d_upper = smin(d_cran, d_cheek, 0.14)
  local d_body = smin(d_upper, d_jaw, 0.10)

  -- Subtle temple indentation above the cheekbones to sharpen skull silhouette.
  local d_temple = sd_ellipse(au, v, 0.84, 0.05, 0.13, 0.11)
  d_body = max(d_body, -d_temple)

  -- Crisp zygomatic hollow under the cheekbones separating cheeks from jaw.
  local d_hollow = sd_ellipse(au, v, 0.64, -0.44, 0.18, 0.15)
  d_body = max(d_body, -d_hollow)

  return d_body
end

-- Inverted-heart nasal cavity in normalized coordinates.
local function in_nose(u, v)
  -- Center nose around (0, -0.23), apex pointing up to v = -0.09, two lobes down to -0.34.
  local x = abs(u)
  local y = -(v + 0.22)  -- flip y so heart points down in y (up in v)
  -- Two lower lobes plus pointed upper bridge.
  local d_lobe = sd_ellipse(x, v, 0.048, -0.275, 0.062, 0.068)
  local d_bridge = sd_ellipse(x, v, 0.0, -0.185, 0.072 * max(0.25, 1.0 - max(0.0, (v + 0.25) * 5.0)), 0.095)
  local d_nose = min(d_lobe, d_bridge)
  -- Carve crisp nasal septum notch at bottom center.
  local d_notch = sd_ellipse(x, v, 0.0, -0.345, 0.022, 0.042)
  return d_nose < 0.0 and d_notch > 0.0 and y > -0.14 and y < 0.14
end

-- Build and cache the 128 x 128 zone map and auxiliary geometry metadata.
local cached = nil

function M.build()
  if cached then return cached end

  local N = M.N
  local EYE_N = 26
  local cxL, cxR, cyE = 42.5, 86.5, 68.5
  local R_IN = 14.8
  local R_OUT = 17.8
  local R_PETAL = 20.8

  -- Sample the 128 x 128 Cypher Stack mask cleanly onto a 26 x 26 grid.
  -- Using cover > 0.38 keeps the diagonal tips sharp at miniature scale.
  local cs_cover = L.cover(EYE_N, EYE_N)
  local cs_eye = {}
  for ej = 1, EYE_N do
    cs_eye[ej] = {}
    for ei = 1, EYE_N do
      cs_eye[ej][ei] = cs_cover[ej][ei] > 0.38
    end
  end

  local zones = {}
  local sdf_grid = {}
  for j = 1, N do
    zones[j] = {}
    sdf_grid[j] = {}
    local v = (j - 64.5) / 64.0
    for i = 1, N do
      local u = (i - 64.5) / 64.0
      local au = abs(u)
      local d = skull_sdf(u, v)
      sdf_grid[j][i] = d

      if d > 0.0 then
        zones[j][i] = M.OUTSIDE
      else
        -- Default interior is bone.
        local z = M.BONE

        -- Outer contour rim (2 cells thick along the silhouette boundary).
        if d > -0.030 then
          z = M.RIM
        end

        -- 1. Forehead floral medallion and scalloped brow crown.
        do
          local fx, fy = u, v - 0.57
          local fr = sqrt(fx * fx + fy * fy)
          local fang = atan(fy, fx)
          local rosette = 0.145 + 0.042 * cos(8.0 * fang)
          if fr < rosette then
            z = M.CROWN
          end
          -- Flanking brow-arch marigold scallops.
          local arch_v = 0.43 + 0.24 * cos(au * 3.1)
          if au > 0.17 and au < 0.58 and abs(v - arch_v) < 0.055 then
            local wave = cos((au - 0.18) * 28.0)
            if wave > -0.15 or abs(v - arch_v) < 0.025 then
              z = M.CROWN
            end
          end
          -- Upper crown crest band.
          if v > 0.72 and au < 0.44 and d < -0.025 then
            z = M.CROWN
          end
        end

        -- 2. Symmetrical cheek floral scrolls and chin ornament.
        do
          -- Cheek floral drop/scroll centered around (0.51, -0.21).
          local cx, cy = au - 0.52, v + 0.21
          local cr = sqrt(cx * cx + cy * cy)
          local cang = atan(cy, cx)
          local petal_r = 0.115 + 0.032 * cos(5.0 * cang)
          if cr < petal_r and d < -0.032 then
            z = M.FILIGREE
          end
          -- Subtle temple dot/leaf flourish.
          if sd_ellipse(au, v, 0.65, 0.26, 0.055, 0.085) < 0.0 and d < -0.032 then
            z = M.FILIGREE
          end
          -- Chin decorative calavera medallion below the teeth.
          if sd_ellipse(au, v, 0.0, -0.805, 0.15, 0.045) < 0.0 and d < -0.025 then
            z = M.FILIGREE
          end
          -- Flanking chin accent dots.
          if sd_ellipse(au, v, 0.22, -0.785, 0.045, 0.038) < 0.0 and d < -0.025 then
            z = M.FILIGREE
          end
        end

        -- 3. Scalloped petals around both eye sockets (applied before orbital rings).
        do
          for _, ecx in ipairs({ cxL, cxR }) do
            local dx, dy = i - ecx, j - cyE
            local er = sqrt(dx * dx + dy * dy)
            if er >= R_OUT and er <= R_PETAL then
              local eang = atan(dy, dx)
              local p_lim = R_OUT + 3.1 * (0.45 + 0.55 * max(0.0, cos(12.0 * eang)))
              if er <= p_lim and d < -0.022 then
                z = M.EYE_PETAL
              end
            end
          end
        end

        -- 4. Inverted-heart nasal cavity.
        if in_nose(u, v) then
          z = M.NOSE
        end

        -- 5. Contoured jaw grin and 6 perfectly symmetric upper/lower teeth.
        do
          local curve = 0.08 * (u * u)
          local mv = v - curve
          -- Outer dark mouth frame.
          local d_mouth = sd_roundbox(u, mv, 0.0, -0.575, 0.350, 0.142, 0.068)
          if d_mouth < 0.0 then
            z = M.TOOTH_GAP
            -- Inner teeth zone (3 columns each side of u = 0, upper and lower rows).
            local d_teeth_box = sd_roundbox(u, mv, 0.0, -0.575, 0.320, 0.114, 0.048)
            if d_teeth_box < 0.0 then
              local col_w = 0.320 / 3.0
              local col_pos = au / col_w
              local col_frac = col_pos - math.floor(col_pos)
              local near_vdiv = (col_pos < 0.14) or (col_frac < 0.14) or (col_frac > 0.86)
              local near_hdiv = abs(mv + 0.575) < 0.017
              if not near_vdiv and not near_hdiv then
                z = M.TEETH
              end
            end
          end
        end

        -- 6. Left and right dark obsidian eye sockets + miniature Cypher Stack eyeballs.
        -- Applied last so eyeballs and obsidian orbital rings never bleed or get clipped.
        do
          local dxL, dyL = i - cxL, j - cyE
          local rL = sqrt(dxL * dxL + dyL * dyL)
          local dxR, dyR = i - cxR, j - cyE
          local rR = sqrt(dxR * dxR + dyR * dyR)

          if rL <= R_OUT then
            z = (rL > R_IN) and M.ORBITAL_RING or M.EYE_BG
          elseif rR <= R_OUT then
            z = (rR > R_IN) and M.ORBITAL_RING or M.EYE_BG
          end

          -- Map left 26 x 26 Cypher Stack logo symmetrically centered at (cxL, cyE).
          local eiL = math.floor(i - cxL + EYE_N * 0.5 + 0.5) + 1
          local ejL = math.floor(j - cyE + EYE_N * 0.5 + 0.5) + 1
          if eiL >= 1 and eiL <= EYE_N and ejL >= 1 and ejL <= EYE_N and cs_eye[ejL][eiL] then
            z = M.EYE_LEFT
          end

          -- Map right 26 x 26 Cypher Stack logo symmetrically centered at (cxR, cyE).
          local eiR = math.floor(i - cxR + EYE_N * 0.5 + 0.5) + 1
          local ejR = math.floor(j - cyE + EYE_N * 0.5 + 0.5) + 1
          if eiR >= 1 and eiR <= EYE_N and ejR >= 1 and ejR <= EYE_N and cs_eye[ejR][eiR] then
            z = M.EYE_RIGHT
          end
        end

        zones[j][i] = z
      end
    end
  end

  cached = {
    N = N,
    zones = zones,
    sdf = sdf_grid,
    eye_n = EYE_N,
    left_eye = { cx = cxL, cy = cyE, r_in = R_IN, r_out = R_OUT },
    right_eye = { cx = cxR, cy = cyE, r_in = R_IN, r_out = R_OUT },
  }
  return cached
end

return M
