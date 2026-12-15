-- design_skyline-varsize: skyline-final with cells of variable size.
-- The same rule 30 automaton runs on the same 52 by 52 cells of the logo. The logo is
-- then drawn as the leaves of a quadtree over its shape: a square wholly inside the
-- logo is one cell up to 4 by 4 fine cells wide, so the cells are large inside the
-- chevron and the diamond and fine along their edges. A leaf is live when half of
-- the fine cells under it are live. Placement, colors and the foot as in skyline-final.

local S = require("sexy_skyline")

return S.build{
  desc = "Skyline, final, with variable-size cells: quadtree leaves of the rule 30 logo, large inside, fine at the edge.",
  label = "RULE 30  QUADTREE",
  field = S.elementary(30),
  varsize = true,
}
