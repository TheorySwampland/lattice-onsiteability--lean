"""Reproduce the small upstream ports for finite graded factors."""
from hashlib import sha256
from pathlib import Path

here = Path(__file__).resolve().parent
lib = here.parents[1] / 'output' / 'PaperLib'
cstar = lib / 'Analysis' / 'CStarAlgebra'
tau = lib / 'TauCeti'
tau.mkdir(exist_ok=True)

def read(name, digest):
    source = (here / (name + '.lean')).read_bytes()
    assert sha256(source).hexdigest() == digest
    return source.decode().splitlines()

p = read('Projection', 'fe36c9982469d00f7b494fafd77187a5f07afd8d2ad715658e53ef63a43fa0d1')
(tau / 'Projection.lean').write_text('\n'.join(
    p[:5] + ['/- Extracted from TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0.',
             '   Retains the two spectral projection lemmas, with reduced imports. -/']
    + p[5:9] + [''] + p[47:75] + ['', 'end Semiring', 'end TauCeti', '']))

f = read('FiniteDimensional', '2165414f67c7047dbd3d395e675a3e3464707405b760b1ade44d6b4f391d7e61')
def port(name, first, last, dep=None):
    lines = ['/- Google DeepMind formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,',
             f'   PaperLib/Analysis/CStarAlgebra/FiniteDimensional.lean lines {first}–{last}.',
             '   Apache-2.0, see PaperLib/LICENSE. Split across modules, imports',
             '   reduced to the selected results and helper visibility adjusted. -/']
    if dep is None:
        lines += [s.replace('import Mathlib.', 'public import Mathlib.') if s.startswith('import ') else s
                  for s in f[:13]]
        lines += ['public import PaperLib.TauCeti.Projection', '']
    else:
        lines += ['module', '', 'public import PaperLib.Analysis.CStarAlgebra.' + dep, ''] + f[51:57]
        if first < 700:
            lines += f[152:156]
    lines += [s.removeprefix('private ') for s in f[first-1:last]]
    if last < 698:
        lines += ['', 'end SimpleMatrix']
    if last == 878:
        lines += ['', 'end ArtinWedderburn']
    lines += ['end CStarAlgebra', '']
    (cstar / (name + '.lean')).write_text('\n'.join(lines))

port('FiniteProjection', 52, 346)
port('FiniteUnits', 348, 591, 'FiniteProjection')
port('FiniteSimple', 593, 698, 'FiniteUnits')
port('FiniteCorner', 700, 878, 'FiniteUnits')
