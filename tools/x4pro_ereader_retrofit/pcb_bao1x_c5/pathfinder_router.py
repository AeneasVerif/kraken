import sys
from pathlib import Path
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from _pathfinder_defs import *
from _pathfinder_p1 import _PathFinderP1Mixin
from _pathfinder_p2 import _PathFinderP2Mixin
from _pathfinder_p3 import _PathFinderP3Mixin

class PathFinderRouter(_PathFinderP1Mixin, _PathFinderP2Mixin, _PathFinderP3Mixin):
    pass
