-- deadmath_ornate.lua: grows an exported sugar-skull-studio design from a digest.
--
-- The exported module holds the geometry: a zone for each cell and, inside a bloom,
-- a mandala or an eye rim, the region, time step and place its automaton is read at.
-- This file repeats grow() of sugar-skull-studio/static/engine.js in integer
-- arithmetic, so one digest gives one picture in the browser and on the page. Change
-- the two together: tests compare their checksums.
--
-- Rows run top first, x and y count from 0 at the top left, as in engine.js.

local SHA = require("deadmath_sha256")
local M = {}

local U32 = 0xffffffff
local ALPHA = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+-"
local DIGIT = {}
for i = 1, #ALPHA do DIGIT[ALPHA:byte(i)] = i - 1 end

-- zone codes, then for each drawn zone its thinning class (0 structure, 1 ground,
-- 2 ornament) and its largest leaf (0 for the design's maxleaf)
local Z = {
  BONE = 1, LACE = 2, LACE2 = 3, CONTOUR = 4, INK = 6, PETAL = 7, PETAL2 = 8, CORE = 9, BEAD = 10, BEAD2 = 11,
  SCROLL = 12, LEAF = 13, EYE = 14, EYE_EDGE = 15, EYE_GAP = 16, SOCKET = 17, IRIS = 18, NOSE = 19, TOOTH = 20,
  MOUTH = 21, RIM = 22, RIM2 = 23, RAY = 25, BEAD3 = 26, RIM3 = 27,
}
local INFO = {
  [1] = { 1, 0 }, [2] = { 1, 0 }, [3] = { 1, 0 }, [4] = { 0, 2 }, [6] = { 0, 1 }, [7] = { 2, 2 }, [8] = { 2, 2 },
  [9] = { 0, 0 }, [10] = { 0, 2 }, [11] = { 0, 2 }, [12] = { 0, 2 }, [13] = { 2, 2 }, [14] = { 0, 0 },
  [15] = { 0, 1 }, [16] = { 0, 2 }, [17] = { 0, 0 }, [18] = { 0, 2 }, [19] = { 0, 0 }, [20] = { 0, 0 },
  [21] = { 0, 2 }, [22] = { 2, 2 }, [23] = { 0, 1 }, [25] = { 2, 2 }, [26] = { 0, 2 }, [27] = { 2, 2 },
}
-- ink indices, the order of KEYS in engine.js
local K = {}
for i, k in ipairs({ "bone", "lace", "laceHi", "maroon", "ink", "ochre", "rust", "ivory", "acc1", "acc1d", "acc2",
  "acc2d", "obsidian", "eyeFill", "eyeRim", "eyeRimV", "contour", "scroll", "lace2", "eyeAlt", "eyeAltV" }) do
  K[k] = i - 1
end
-- colour schemes of a bloom: petal, vein, inner petal, inner vein, core
local SCHEMES = {
  { K.ochre, K.rust, K.maroon, K.ochre, K.acc1 },
  { K.maroon, K.ochre, K.ochre, K.rust, K.ivory },
  { K.ochre, K.rust, K.ivory, K.maroon, K.acc2 },
  { K.acc1, K.acc1d, K.ochre, K.maroon, K.acc2 },
  { K.acc2, K.ochre, K.ivory, K.maroon, K.acc1 },
}
local PRIMES = { 7, 11, 13, 17 }

local function round(x) return math.floor(x + 0.5) end

local function rank(x, y, salt)
  local h = ((x * 73856093) ~ (y * 19349663) ~ salt) & U32
  h = ((h ~ (h >> 15)) * 0x2c1b3c6d) & U32
  h = ((h ~ (h >> 12)) * 0x297a2d39) & U32
  return (h ~ (h >> 15)) & U32
end

local function rng(seed)
  local s = seed & U32
  if s == 0 then s = 0x517cc1b7 end
  local function nxt()
    s = (s ~ (s << 13)) & U32
    s = s ~ (s >> 17)
    s = (s ~ (s << 5)) & U32
    return s
  end
  return {
    int = function(n) return (nxt() >> 8) % n end,
    chance = function(m) return (nxt() >> 8) % 1000 < m end,
  }
end

-- one cell of a line automaton, elementary or additive over the field of three elements
local function stepper(rule)
  if rule == "mod3" then return function(l, c, r) return (l + c + r) % 3 end, 3 end
  local w = math.tointeger(tonumber(rule))
  return function(l, c, r)
    return (w >> ((l ~= 0 and 4 or 0) + (c ~= 0 and 2 or 0) + (r ~= 0 and 1 or 0))) & 1
  end, 2
end

-- a folded polar automaton: time runs outward, both ends of the half petal reflect
local function polar(rule, w, h, R)
  local f, m = stepper(rule)
  local row, g = {}, {}
  for s = 0, w - 1 do row[s] = R.int(m) end
  row[0] = 1
  g[0] = row
  for t = 1, h - 1 do
    local nx, any = {}, 0
    for s = 0, w - 1 do
      local v = f(row[s > 0 and s - 1 or 0], row[s], row[s < w - 1 and s + 1 or s])
      nx[s] = v
      if v ~= 0 then any = any + 1 end
    end
    if any == 0 or any == w then
      local s = R.int(w)
      nx[s] = nx[s] ~= 0 and 0 or 1
    end
    g[t], row = nx, nx
  end
  return g
end

-- a planar automaton on the right half of the coarse lattice, reflected in the axis
local function planar(rule, mask, w, h, gens, dens, R)
  local g, last = {}, w * h - 1
  for c = 0, last do g[c] = 0 end
  local function val(a, x, y)
    if y < 0 or y >= h or x >= w then return 0 end
    return a[y * w + (x < 0 and -1 - x or x)]
  end
  local function inm(x, y) return y >= 0 and y < h and x < w and mask[y * w + (x < 0 and -1 - x or x)] end
  local function copy(a) local o = {} for c = 0, last do o[c] = a[c] end return o end

  if rule == "lace" then                          -- growth with exactly one live edge neighbour
    local seed = math.max(10, dens // 5)
    for c = 0, last do if mask[c] then g[c] = R.chance(seed) and 1 or 0 end end
    for _ = 1, gens do
      local o = copy(g)
      for y = 0, h - 1 do
        for x = 0, w - 1 do
          local c = y * w + x
          if mask[c] and g[c] == 0
            and val(g, x - 1, y) + val(g, x + 1, y) + val(g, x, y - 1) + val(g, x, y + 1) == 1 then o[c] = 1 end
        end
      end
      g = o
    end
  elseif rule == "filigree" then                  -- B3/S2345, the carved Life-like rule
    for c = 0, last do if mask[c] then g[c] = R.chance(dens) and 1 or 0 end end
    for _ = 1, gens do
      local o = {}
      for y = 0, h - 1 do
        for x = 0, w - 1 do
          local c = y * w + x
          o[c] = 0
          if mask[c] then
            local n = 0
            for b = -1, 1 do
              for a = -1, 1 do if a ~= 0 or b ~= 0 then n = n + val(g, x + a, y + b) end end
            end
            if g[c] == 1 then o[c] = (n >= 2 and n <= 5) and 1 or 0 else o[c] = n == 3 and 1 or 0 end
          end
        end
      end
      g = o
    end
  elseif rule == "cyclic" then                    -- excitable medium of eight states
    for c = 0, last do g[c] = mask[c] and R.int(8) or -1 end
    for _ = 1, gens * 2 do
      local o = copy(g)
      for y = 0, h - 1 do
        for x = 0, w - 1 do
          local c = y * w + x
          if mask[c] then
            local nx, hit = (g[c] + 1) % 8, false
            for b = -1, 1 do
              for a = -1, 1 do
                if (a ~= 0 or b ~= 0) and inm(x + a, y + b) and val(g, x + a, y + b) == nx then hit = true end
              end
            end
            if hit then o[c] = nx end
          end
        end
      end
      g = o
    end
    local cut = 1 + dens * 5 // 1000
    for c = 0, last do
      local v = g[c]
      g[c] = v < 0 and 0 or v < cut and 1 or v == cut and 2 or 0
    end
  else                                            -- a line automaton run down the mask
    local f, m = stepper(rule)
    for y = 0, h - 1 do
      for x = 0, w - 1 do
        local c = y * w + x
        if mask[c] then
          local fed = inm(x - 1, y - 1) or inm(x, y - 1) or inm(x + 1, y - 1)
          if not fed or y % (gens + 2) == 0 then
            g[c] = R.chance(dens) and 1 + R.int(m - 1) or 0
          else
            g[c] = f(val(g, x - 1, y - 1), val(g, x, y - 1), val(g, x + 1, y - 1))
            if R.chance(30) then g[c] = g[c] ~= 0 and 0 or 1 end
          end
        end
      end
    end
  end
  return g
end

local function decode(rows, N)
  local a = {}
  for j = 0, N - 1 do
    local s = rows[j + 1]
    assert(#s == N, "deadmath_ornate: a row of the exported grid has the wrong length")
    for i = 1, N do a[j * N + i - 1] = DIGIT[s:byte(i)] end
  end
  return a
end

local function ceildiv(a, b) return (a + b - 1) // b end

-- design: the exported table. hash: 64 hex digits. Returns { n, cells, hist, checksum },
-- a cell being { x, y, s, c = ink index, h = shade index }.
function M.grow(design, hash)
  local p, N = design.params, design.n
  local H = N // 2
  local zone, reg = decode(design.zones, N), decode(design.region, N)
  local tt, ss = decode(design.time, N), decode(design.place, N)
  local function seed(salt) return SHA.hash32(hash, salt & U32) end
  local live1000 = round(p.leaflive * 1000)
  local val = {}
  for c = 0, N * N - 1 do val[c] = 0 end

  -- planar lace on the coarse lattice
  local P = p.pitch
  local w, h = H // P, N // P
  for _, job in ipairs({ { Z.LACE, 0x13579bdf, round(p.density * 1000) },
    { Z.LACE2, 0x2468ace1, round((0.15 + 0.6 * p.scroll) * 1000) } }) do
    local z, mask = job[1], {}
    for y = 0, h - 1 do
      for x = 0, w - 1 do
        local all = true
        for q = 0, P - 1 do
          for r = 0, P - 1 do if zone[(y * P + q) * N + H + x * P + r] ~= z then all = false end end
        end
        mask[y * w + x] = all
      end
    end
    local g = planar(p.craniumRule, mask, w, h, p.gens, job[3], rng(seed(job[2])))
    for j = 0, N - 1 do
      for i = 0, H - 1 do
        if zone[j * N + H + i] == z then
          local v = g[(j // P) * w + i // P]
          val[j * N + H + i], val[j * N + H - 1 - i] = v, v
        end
      end
    end
  end

  -- polar automata, one per region
  local polars, scheme = {}, {}
  for q = 0, #design.regions - 1 do
    local kind, rw, rh = table.unpack(design.regions[q + 1])
    if kind ~= "none" then
      local rule = (kind == "rim" or kind == "gap" or kind == "eye") and p.rimRule or p.mandalaRule
      polars[q] = { w = rw, h = rh, g = polar(rule, rw, rh, rng(seed(0x48b13579 + q * 0x9e37))) }
    end
    local x = seed(0x7e41d0b7 + q * 0x6d2b)
    if kind == "mandala" then scheme[q] = p.mandala == "heart" and 0 or x % 3
    elseif kind == "ray" then scheme[q] = x % 2
    else scheme[q] = x % #SCHEMES end
  end
  for c = 0, N * N - 1 do
    local q = reg[c]
    if q ~= 0 then val[c] = polars[q].g[tt[c] % polars[q].h][ss[c] % polars[q].w] end
  end

  -- quadtree leaves: one zone and one region to a leaf. Above the pitch of its
  -- automaton, lace merges only where it is calm or nearly full.
  local leaves, Q = {}, 1
  while Q < N do Q = Q * 2 end
  local off = (Q - N) // 2
  local function split(a, d, s)
    local first, same, cnt, two, any = -1, true, 0, 0, false
    for j = d, d + s - 1 do
      for i = a, a + s - 1 do
        local x, y, key = i - off, j - off, 0
        if x >= 0 and x < N and y >= 0 and y < N then
          local c = y * N + x
          if INFO[zone[c]] then
            key, any = zone[c] * 64 + reg[c], true
            if val[c] ~= 0 then cnt = cnt + 1 end
            if val[c] == 2 then two = two + 1 end
          end
        end
        if first < 0 then first = key elseif key ~= first then same = false end
      end
    end
    if not any then return end
    local z = first >> 6
    local info = same and first ~= 0 and INFO[z]
    if info then
      local lace = z == Z.LACE or z == Z.LACE2
      local open = not lace or s <= P or cnt == 0 or cnt * 1000 >= (1000 - live1000) * s * s
      local cap = info[2] ~= 0 and math.min(info[2], p.maxleaf) or p.maxleaf
      if open and s <= cap then
        local on
        if info[1] == 1 then on = cnt * 1000 >= live1000 * s * s else on = cnt * 2 > s * s end
        leaves[#leaves + 1] = { x = a - off, y = d - off, s = s, z = z, r = first & 63,
          v = (cnt > 0 and on) and (two * 2 > cnt and 2 or 1) or 0 }
        return
      end
    end
    local t = s // 2
    split(a, d, t) split(a + t, d, t) split(a, d + t, t) split(a + t, d + t, t)
  end
  split(0, 0, Q)
  table.sort(leaves, function(f, g) if f.y ~= g.y then return f.y < g.y end return f.x < g.x end)

  -- colours
  local shade, flip = seed(0x369cf258), seed(0x5a7e91c3) & 1
  local glow = p.eyeMode == "obsidian-glow"
  local plain = {
    [Z.BONE] = K.bone, [Z.CONTOUR] = K.contour, [Z.INK] = K.ink, [Z.BEAD] = K.ochre, [Z.BEAD2] = K.acc1,
    [Z.BEAD3] = K.acc2, [Z.SCROLL] = K.scroll, [Z.EYE] = K.eyeFill, [Z.SOCKET] = K.obsidian, [Z.NOSE] = K.obsidian,
    [Z.TOOTH] = K.ivory, [Z.MOUTH] = K.ink,
  }
  local pair = {                                  -- dead, live
    [Z.LEAF] = { K.acc1, K.acc1d }, [Z.EYE_GAP] = { K.eyeRim, K.eyeRimV }, [Z.RIM] = { K.eyeRim, K.eyeRimV },
    [Z.RIM2] = { K.maroon, K.ivory }, [Z.RIM3] = { K.eyeAlt, K.eyeAltV },
  }
  for _, q in ipairs(leaves) do
    local S, v, z, c = SCHEMES[scheme[q.r] + 1], q.v, q.z, nil
    local left = q.x < H
    if plain[z] then c = plain[z]
    elseif pair[z] then c = pair[z][v ~= 0 and 2 or 1]
    elseif z == Z.LACE then c = v == 2 and K.laceHi or v == 1 and K.lace or K.bone
    elseif z == Z.LACE2 then c = v == 2 and K.lace or v == 1 and K.lace2 or K.bone
    elseif z == Z.PETAL or z == Z.RAY then c = v ~= 0 and S[2] or S[1]
    elseif z == Z.PETAL2 then c = v ~= 0 and S[4] or S[3]
    elseif z == Z.CORE then c = S[5]
    elseif z == Z.EYE_EDGE then
      if not glow then c = K.ivory
      elseif left then c = flip == 1 and K.acc2 or K.acc1
      else c = flip == 1 and K.acc1 or K.acc2 end
    else                                          -- IRIS
      local a = (v ~= 0 and 1 or 0) ~ (left and flip or 1 - flip)
      c = a == 1 and K.acc1 or K.acc2
    end
    q.c = c
    local m = rank(q.x, q.y, shade) % 8
    q.h = m < 5 and 0 or m < 7 and 1 or 2
  end

  -- a prime count of lace leaves turns to the two accents
  local lace = {}
  for _, q in ipairs(leaves) do if (q.z == Z.LACE or q.z == Z.LACE2) and q.v ~= 0 then lace[#lace + 1] = q end end
  local A = rng(seed(0x517cc1b7))
  for t = 1, math.min(PRIMES[A.int(4) + 1], #lace) do
    local j = t + A.int(#lace - t + 1)
    lace[j], lace[t] = lace[t], lace[j]
    lace[t].c = A.int(2) == 1 and K.acc1 or K.acc2
  end

  -- thinning: keep the lowest ranks, ceil(2n / 3) of the ground at the default
  local pc, salt = round(p.keep * 100), seed(0x9e3779b9)
  local num, den = pc, 100
  if pc == 67 then num, den = 2, 3 end
  for cls = 1, 2 do
    local L = {}
    for _, q in ipairs(leaves) do if INFO[q.z][1] == cls then q.k = rank(q.x, q.y, salt) L[#L + 1] = q end end
    table.sort(L, function(f, g)
      if f.k ~= g.k then return f.k < g.k end
      if f.y ~= g.y then return f.y < g.y end
      return f.x < g.x
    end)
    local n = cls == 1 and ceildiv(num * #L, den) or ceildiv((num + 5 * den) * #L, 6 * den)
    for t = n + 1, #L do L[t].cut = true end
  end

  local cells, hist, sum = {}, { [1] = 0, [2] = 0, [4] = 0, [8] = 0 }, 0x811c9dc5
  for _, q in ipairs(leaves) do
    if not q.cut then
      cells[#cells + 1] = q
      hist[q.s] = hist[q.s] + 1
      for _, v in ipairs({ q.x, q.y, q.s, q.c, q.h }) do sum = ((sum ~ v) * 0x01000193) & U32 end
    end
  end
  return { n = N, cells = cells, hist = hist, total = #leaves, checksum = string.format("%08x", sum) }
end

return M
