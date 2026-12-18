"""Bounded checks for section 4 of reviewer-guidance-common-split-stage-2.md."""
from collections import Counter
from dataclasses import replace, asdict
from itertools import product
import json

from search_common_split import search, common, release_family
from search_owned_frames import (EMPTY, compose, matches, physical, actions,
                                 overlapping_family, sampled_family)


def read(m, i, x):
    return next((v for a, v in reversed(m.buffers[i]) if a == x), m.heap[x - 1])


def projection():
    counts = Counter()
    for family in (overlapping_family(), release_family(), sampled_family()):
        for frame, _, local, pool in family:
            compose.cache_clear()
            data = replace(frame, blocked=0)
            token = replace(EMPTY, blocked=frame.blocked)
            for combined in compose("ov", frame, local):
                for world in compose("sp", pool, combined):
                    if not matches(pool, frame, local, world, "ov"):
                        continue
                    counts["worlds"] += 1
                    candidates = [m for c in compose("ov", token, local)
                                  for m in compose("sp", pool, c)
                                  if matches(pool, token, local, m, "dj")
                                  and world in compose("ov", data, m)]
                    if not candidates:
                        return dict(error="projection", world=asdict(world))
                    for m in candidates:
                        for i, x in product(range(2), range(1, 4)):
                            if read(m, i, x) is not None:
                                counts["reads"] += 1
                                if read(m, i, x) != read(world, i, x):
                                    return dict(error="read", world=asdict(world))
                        for op, i, after in actions(world):
                            if op == "release":
                                continue
                            if op == "store" and read(m, i, after.buffers[i][-1][0]) is None:
                                continue  # local safety would exclude this access
                            counts[op] += 1
                            if not any(op == op2 and i == j and
                                       (op != "store" or after.buffers[i][-1] == small.buffers[j][-1])
                                       and physical(after) in map(physical, compose("ov", data, small))
                                       for op2, j, small in actions(m)):
                                return dict(error=op, world=asdict(world))
    return dict(counts=counts, error=None)


def exchange():
    # With diagonal units both directions under test would allow a swap.
    atoms = [EMPTY, replace(EMPTY, marks=1),
             replace(EMPTY, buffers=(((1, 0),), ()))]
    for a, b in product(atoms, repeat=2):
        for out in common(a, b):
            if out not in compose("tm", b, a):
                return dict(first=asdict(a), second=asdict(b), whole=asdict(out))
    return None


if __name__ == "__main__":
    for mode in ("dj", "ov"):
        print(json.dumps(dict(right=mode, **search(mode, right=True)), sort_keys=True), flush=True)
    print(json.dumps(dict(projection=projection(), exchange=exchange()), sort_keys=True))
