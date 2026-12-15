-- design_skyline-r247: skyline-final-2 bred in the cover breeder. The logo, 32 cells of
-- 0.2 cm across (6.4 cm square), runs rule 247 down from the top edge of the mask,
-- flipping a cell with probability 0.05, drawn as quadtree leaves of at most 2 cells
-- in the five teals. The foot is rule 150 from 10 seed cells moved by up to 2 cells,
-- 12 rows deep, in the lightest teal. Logo seed 5695 and foot seed 3462 are fixed, so
-- the package's seed does not change the picture.

local S = require("sexy_skyline")
local A = require("sexy_ca")

return S.build{
  desc = "Skyline, rule 247: the Cypher Stack logo 6.4 cm square as quadtree leaves of a rule 247 automaton run down the mask in five teals, over a rule 150 foot in the lightest teal, halfway between the title rule and the date.",
  label = "RULE 247  QUADTREE",
  field = function(rng, mask) return A.field(247, mask, "down", 1, 0.05, rng) end,
  varsize = true,
  NL = 32,
  maxleaf = 2,
  leaflive = 0.25,
  colors = S.teals,
  foot = { rule = 150, seeds = 10, jitter = 2, rows = 12, ink = S.teals[5] },
  seed = 5695,
  footseed = 3462,
}
