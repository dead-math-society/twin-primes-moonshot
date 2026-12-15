-- design_skyline-r110: skyline-final with rule 110 in the logo.
-- Everything is as in skyline-final: the rule 90 foot in turquoise, the logo halfway
-- between the title rule and the date, cells 0.2 cm wide, the rainbow counter. Only
-- the elementary rule that grows up through the shape of the logo is 110, not 30.

local S = require("sexy_skyline")

return S.build{
  desc = "Skyline, final, with rule 110 as the logo automaton.",
  label = "RULE 110",
  field = S.elementary(110),
}
