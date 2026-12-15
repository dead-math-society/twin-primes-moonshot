-- design_skyline-life: skyline-final with a Life-like maze automaton in the logo.
-- Everything is as in skyline-final: the rule 90 foot in turquoise, the logo halfway
-- between the title rule and the date, cells 0.2 cm wide, the rainbow counter. The
-- logo is a soup of density 0.45 inside its shape, run for 45 generations of the
-- maze rule B3/S12345, as in hilbertmaze. Cells outside the shape stay dead.

local S = require("sexy_skyline")

return S.build{
  desc = "Skyline, final, with the maze rule B3/S12345 as the logo automaton.",
  label = "B3/S12345",
  field = S.lifelike("3", "12345", 45, 0.45),
}
