-- design_skyline-final: skyline as the owner picked it, with the changes asked.
-- Horizon's rule 90 pyramids on the foot in the turquoise of skyline's logo, and the
-- Cypher Stack logo as a rule 30 automaton grown up through its shape, each live cell
-- in the next color of red, orange, yellow, green, blue, violet. Cells twice the
-- side of skyline's, the logo halfway between the title rule and the date. See
-- sexy_skyline.lua for the placement, the cell size and the color order. No ground.

local S = require("sexy_skyline")

return S.build{
  desc = "Skyline, final: rule 90 foot in turquoise, the Cypher Stack logo as a rainbow rule 30 automaton halfway between the title rule and the date, cells twice as wide.",
  label = "RULE 30",
  field = S.elementary(30),
}
