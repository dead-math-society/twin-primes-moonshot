-- design_skyline-final-2: skyline-varsize at the logo size of skyline, in the teal.
-- The rule 30 logo is 5.2 cm square, 26 fine cells of 0.2 cm across, half the 52 of
-- skyline-varsize. It is drawn as the leaves of a quadtree over its shape, 0.2, 0.4 or
-- 0.8 cm wide (maxleaf 4 fine cells). Each live leaf takes the next of five lightness
-- steps of the foot's teal (S.teals), by the counter mod 5 that the rainbow used.
-- Placement and the foot as in skyline-final, see sexy_skyline.lua.

local S = require("sexy_skyline")

return S.build{
  desc = "Skyline, final 2: rule 90 foot in teal, the Cypher Stack logo 5.2 cm square as coarse quadtree leaves of a rule 30 automaton in five lightness steps of the teal, halfway between the title rule and the date.",
  label = "RULE 30  QUADTREE",
  field = S.elementary(30),
  varsize = true,
  NL = 26,
  colors = S.teals,
}
