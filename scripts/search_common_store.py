"""Look for a store separating left, right and spatial framing on one FIFO."""
from itertools import permutations
import json

for x, y in permutations((1, 2)):
    old, frame, new = (x, 0), (y, 0), (x, 9)
    # Each write atom contributes its singleton or nothing after flushing.
    # Three pending entries force the former on all three atoms.
    for before in permutations((old, frame)):
        after = before + (new,)
        if before == (old, frame) and after != (old, new, frame) and after != (frame, old, new):
            print(json.dumps(dict(before=before, after=after, right=(old, new, frame),
                                  left=(frame, old, new))))
