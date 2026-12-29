"""Read the pinned public proof.lean on stdin. Table arithmetic only."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from itertools import permutations
import re
import sys

if not __debug__:
    raise SystemExit("Run without -O")

data = sys.stdin.buffer.read()
assert sha256(data).hexdigest() == "3ec85d9816c280d3b92a1b59bf6e045f8bc9181d0b52864cfc2c1c3d0ef82412"
source = data.decode("utf8")


def array(name):
    body = source.split("def " + name + " :", 1)[1].split(":=", 1)[1]
    return literal_eval(body[:body.index("\n]")+2].replace("#", "").strip())


nets = [frames for group in array("netTable") for frames, tree in group]
poses = array("coveringPoses")
assert len(nets) == len(poses) == 261
chunks = re.findall(r"^def coverOwnerBlock(\d+) .*:= #(\[.*\])$", source, re.M)
assert [int(i) for i, _ in chunks] == list(range(66))
owner = [v for i, row in chunks for v in literal_eval(row)]
assert sorted(owner) == list(range(2088))

# decodeNetFrame, permOfCode, coveringPose, GridPlacement.followedBy
axes = list(permutations(range(3)))
for i, (offset, order, flips) in enumerate(poses):
    assert len(nets[i]) == 8
    for j, v in enumerate(nets[i]):
        p = [v // (48 * 16**k) % 16 - 7 for k in (2, 1, 0)]
        x, y, z = [(-1 if flips >> k & 1 else 1)*p[a]
                   for k, a in enumerate(axes[order])]
        h = offset + x + 2*y + 4*z
        assert 0 <= h < 2088 and owner[h] == 8*i+j

# Cut each time every owner seen so far has supplied all eight facets.
seen, counts, start = set(), Counter(), 0
for end, v in enumerate(owner, 1):
    seen.add(v//8)
    if 8*len(seen) == end:
        counts[(end-start)//8] += 1
        start = end
assert counts == {1: 9, 2: 120, 3: 4} and start == 2088
print("2088 exact levels in the public table, 133 intervals:", dict(counts))
