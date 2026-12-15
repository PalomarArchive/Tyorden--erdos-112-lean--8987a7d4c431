-- Root of the library `Erdos112Quadratic`, added 15 December 2026. The four files it imports
-- were written by AI agents (Claude) for the author; see the provenance comment in each file.
-- They prove k(n,3) <= n(n-1)+1 for every n >= 6 FROM five finite statements that Lean does not
-- check (see the section "Conditional bound" of README.md).
module

public import Erdos112.Quadratic.K73
public import Erdos112.Quadratic.KQuad
public import Erdos112.Quadratic.KQuad1
public import Erdos112.Quadratic.K63

@[expose] public section
