import os
import sys


def _layout(n):
    peers = []
    for r in range(n):
        for c in range(n):
            p = [r * n + cc for cc in range(n) if cc != c]
            p += [rr * n + c for rr in range(n) if rr != r]
            peers.append(tuple(p))
    units = [tuple(r * n + c for c in range(n)) for r in range(n)]
    units += [tuple(r * n + c for r in range(n)) for c in range(n)]
    return tuple(peers), tuple(units)


_LAYOUT = {n: _layout(n) for n in range(4, 9)}


def solve_one(n, grid, ineq):
    cells = n * n
    full = (1 << n) - 1
    peers, units = _LAYOUT[n]
    out_nb = [[] for _ in range(cells)]
    in_nb = [[] for _ in range(cells)]
    for a, b in ineq:
        out_nb[a].append(b)
        in_nb[b].append(a)
    out_nb = [tuple(x) for x in out_nb]
    in_nb = [tuple(x) for x in in_nb]
    degree = [len(out_nb[i]) + len(in_nb[i]) for i in range(cells)]

    # Longest inequality chains give hard min/max bounds per cell.
    # The inequality graph of a solvable puzzle is acyclic; iterate
    # relaxation at most n times.
    lo = [0] * cells          # number of forced smaller cells below
    hi = [0] * cells          # number of forced larger cells above
    for _ in range(n):
        changed = False
        for a, b in ineq:
            if lo[b] < lo[a] + 1:
                lo[b] = lo[a] + 1
                changed = True
            if hi[a] < hi[b] + 1:
                hi[a] = hi[b] + 1
                changed = True
        if not changed:
            break

    dom0 = []
    for i, v in enumerate(grid):
        if v:
            dom0.append(1 << (v - 1))
        else:
            m = full
            # values 1..lo[i] and n-hi[i]+1..n are impossible
            m &= full << lo[i]
            m &= (1 << (n - hi[i])) - 1
            dom0.append(m & full)
    # Remove given values from row/column mates up front.
    for i, v in enumerate(grid):
        if v:
            bit = 1 << (v - 1)
            for p in peers[i]:
                if not grid[p]:
                    dom0[p] &= ~bit

    def propagate(dom, queue):
        inq = bytearray(cells)
        dq = []
        for i in queue:
            if not inq[i]:
                inq[i] = 1
                dq.append(i)
        while dq:
            i = dq.pop()
            inq[i] = 0
            m = dom[i]
            if m == 0:
                return False
            if m & (m - 1) == 0:
                # singleton: value leaves row and column
                for p in peers[i]:
                    pm = dom[p]
                    if pm & m:
                        pm &= ~m
                        if pm == 0:
                            return False
                        dom[p] = pm
                        if not inq[p]:
                            inq[p] = 1
                            dq.append(p)
            # i < b  =>  b > min(i);  a < i  =>  a < max(i)
            if out_nb[i]:
                low_bit = m & -m
                keep = full & ~(low_bit | (low_bit - 1))  # bits above min
                for b in out_nb[i]:
                    bm = dom[b]
                    nb = bm & keep
                    if nb != bm:
                        if nb == 0:
                            return False
                        dom[b] = nb
                        if not inq[b]:
                            inq[b] = 1
                            dq.append(b)
            if in_nb[i]:
                high_bit = 1 << (m.bit_length() - 1)
                keep = high_bit - 1  # bits below max
                for a in in_nb[i]:
                    am = dom[a]
                    na = am & keep
                    if na != am:
                        if na == 0:
                            return False
                        dom[a] = na
                        if not inq[a]:
                            inq[a] = 1
                            dq.append(a)
        return True

    def hidden_singles(dom):
        """Assign values that fit in only one cell of a row/column.
        Returns True if anything changed, False if not, None on conflict."""
        changed_any = False
        while True:
            changed = []
            for unit in units:
                seen_once = 0
                seen_twice = 0
                for i in unit:
                    m = dom[i]
                    seen_twice |= seen_once & m
                    seen_once |= m
                if seen_once != full:
                    return None
                singles = seen_once & ~seen_twice
                if singles:
                    for i in unit:
                        m = dom[i]
                        hit = m & singles
                        if hit and m & (m - 1):
                            if hit & (hit - 1):
                                return None
                            dom[i] = hit
                            changed.append(i)
                            changed_any = True
            if not changed:
                return changed_any
            if not propagate(dom, changed):
                return None

    sys.setrecursionlimit(10000)

    def search(dom):
        # pick MRV cell, tie-break on inequality degree
        best = -1
        best_cnt = n + 1
        best_deg = -1
        for i in range(cells):
            m = dom[i]
            if m & (m - 1):
                cnt = m.bit_count()
                if cnt < best_cnt or (cnt == best_cnt and degree[i] > best_deg):
                    best = i
                    best_cnt = cnt
                    best_deg = degree[i]
        if best < 0:
            return dom
        m = dom[best]
        while m:
            bit = m & -m
            m ^= bit
            nd = dom[:]
            nd[best] = bit
            if propagate(nd, (best,)):
                hs = hidden_singles(nd)
                if hs is not None:
                    got = search(nd)
                    if got is not None:
                        return got
        return None

    dom = dom0[:]
    if not propagate(dom, range(cells)):
        return grid
    if hidden_singles(dom) is None:
        return grid
    got = search(dom)
    if got is None:
        return grid
    return [d.bit_length() for d in got]


def solve_batch(data):
    nums = list(map(int, data.split()))
    if not nums:
        return ""
    pos = 0
    t = nums[pos]
    pos += 1
    out_lines = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        grid = nums[pos:pos + n * n]
        pos += n * n
        ineq = []
        for _ in range(k):
            r1, c1, r2, c2 = nums[pos:pos + 4]
            pos += 4
            ineq.append((r1 * n + c1, r2 * n + c2))
        sol = solve_one(n, grid, ineq)
        for r in range(n):
            out_lines.append(" ".join(map(str, sol[r * n:(r + 1) * n])))
    return "\n".join(out_lines) + "\n"


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    name = None
    try:
        for fn in sorted(os.listdir(in_dir)):
            if fn.endswith(".in"):
                name = fn
                break
    except OSError:
        name = None
    if name is not None:
        with open(os.path.join(in_dir, name), "rb") as f:
            data = f.read()
        result = solve_batch(data)
        out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
        os.makedirs(out_dir, exist_ok=True)
        with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as f:
            f.write(result)
    else:
        data = sys.stdin.buffer.read()
        sys.stdout.write(solve_batch(data))


if __name__ == "__main__":
    main()
