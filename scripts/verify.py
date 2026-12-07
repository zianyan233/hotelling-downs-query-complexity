"""Exact Hotelling–Downs certificates for atomic and nonatomic electorates.

Run with Python 3.9 or later. Each test derives its payoffs from nearest-candidate
shares or integrated densities. The transcript in results.txt is for comparison.
"""

from bisect import bisect_left
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import lcm


def legal(y, opponents, delta):
    # None permits co-location. Zero requires distinct sites without a margin.
    return delta is None or all(y != s and abs(y - s) >= delta for s in opponents)


def shares(y, radii):
    """Share of each atom won by one entrant. radii holds (atom, radius, tie count)."""
    row = []
    for p, radius, count in radii:
        distance = abs(p - y)
        if radius is None or distance < radius:
            row.append(Q(1))
        elif distance == radius:
            row.append(Q(1, count + 1))
        else:
            row.append(Q(0))
    return tuple(row)


def move_table(sites, end, profile, i, delta):
    """Incumbent row and all attainable rows, including singleton events."""
    opponents = profile[:i] + profile[i + 1:]
    assert legal(profile[i], opponents, delta)
    events = {Q(0), Q(end), *map(Q, opponents)}
    if delta is not None:
        for s in opponents:
            events.update((s - delta, s + delta))
    radii = []
    for p in sites:
        distances = [abs(p - s) for s in opponents]
        radius = min(distances, default=None)
        radii.append((p, radius, distances.count(radius)))
        if radius is not None:
            events.update((p - radius, p + radius))
    events = sorted(Q(x) for x in events if 0 <= x <= end)
    samples = events + [(a + b) / 2 for a, b in zip(events, events[1:])]
    menu = {shares(y, radii) for y in samples if legal(y, opponents, delta)}
    current = shares(profile[i], radii)
    assert current in menu
    return current, menu


def dot(row, weights):
    return sum((a * b for a, b in zip(row, weights)), Q(0))


def regrets(sites, weights, profile, delta):
    result = []
    for i in range(len(profile)):
        current, menu = move_table(sites, sites[-1], profile, i, delta)
        result.append(max(dot(row, weights) for row in menu) - dot(current, weights))
    return tuple(result)


def positions(gaps):
    sites = [0]
    for gap in gaps:
        sites.append(sites[-1] + gap)
    return tuple(sites)


def can_combine(sites, j, i):
    """Can the mover win both her original atom and the vacancy outright?"""
    if abs(i - j) != 1:
        return False
    other = 2 * j - i
    outer = 2 * i - j
    if not 0 <= other < len(sites) or not 0 <= outer < len(sites):
        return True
    g = abs(sites[i] - sites[j])
    h = abs(sites[other] - sites[j])
    b = abs(sites[outer] - sites[i])
    return g - h < b


def check_vacancies():
    checks = 0
    vacancy_profiles = 0
    equality_instances = 0
    for m in (2, 3, 4):
        for gaps in product((2, 4, 7), repeat=m):
            sites = positions(gaps)
            # Compile the generic continuum oracle once per geometry. With a
            # vacancy only two atoms are accessible, so doubled shares suffice.
            rows = []
            for j in range(m + 1):
                occupied = tuple(i for i in range(m + 1) if i != j)
                profile = tuple(sites[i] for i in occupied)
                nearest = min(abs(s - sites[j]) for s in profile)
                winners = tuple(s for s in profile if abs(s - sites[j]) == nearest)
                movers = []
                for label, i in enumerate(occupied):
                    current, menu = move_table(sites, sites[-1], profile, label, min(gaps))
                    share = 2 // len(winners) if sites[i] in winners else 0
                    assert current[i] == 1 and 2 * current[j] == share
                    assert all(all(not v for k, v in enumerate(row) if k not in (i, j))
                               for row in menu)
                    pairs = {(2 * row[i], 2 * row[j]) for row in menu}
                    assert all(u.denominator == v.denominator == 1 for u, v in pairs)
                    moves = tuple((int(u), int(v)) for u, v in pairs)
                    movers.append((i, share, moves, can_combine(sites, j, i)))
                rows.append(movers)
            for weights in product((1, 2, 3), repeat=m + 1):
                by_vacancy = []
                for j, movers in enumerate(rows):
                    gains = []
                    for i, share, moves, combine in movers:
                        a, b = weights[i], weights[j]
                        best2 = max(u * a + v * b for u, v in moves)
                        predicted = a + b if combine else max(a, b)
                        assert best2 == 2 * predicted
                        gains.append(best2 - 2 * a - share * b)
                        checks += 1
                    by_vacancy.append(max(gains))
                    vacancy_profiles += 1
                opt2 = min(by_vacancy)
                assert opt2 * (m + 3) <= 2 * sum(weights)
                if m == 2:
                    assert opt2 == 0
                if opt2 * (m + 3) == 2 * sum(weights):
                    t = min(weights)
                    assert weights == (2 * t,) + (t,) * (m - 1) + (2 * t,)
                    equality_instances += 1
    print(f'One-vacancy exhaustive test: {vacancy_profiles} weighted profiles, '
          f'{checks} individual best replies, {equality_instances} extremal instances.')


def check_family():
    for m in range(3, 15):
        sites = positions(([4, 7] * m)[:m])
        weights = (2,) + (1,) * (m - 1) + (2,)
        totals = []
        for j in range(m + 1):
            profile = sites[:j] + sites[j + 1:]
            totals.append(max(regrets(sites, weights, profile, Q(1))))
        assert totals == [1] * (m + 1)
        if m >= 5:
            profile = sites[:2] + (13,) + sites[4:]
            assert regrets(sites, weights, profile, Q(1)) == (0,) * m
            assert regrets(sites, weights, profile, Q(0)) == (0,) * m
    print('Alternating gaps 4,7: every vacancy has raw regret 1 for m=3..14; '
          'the off-support profile has regret 0 for m=5..14.')
    print('m=5: sites=(0,4,11,15,22,26), weights=(2,1,1,1,1,2), '
          'PNE=(0,4,13,22,26), optimal supported regret=1/8.')


def compress(profile):
    def folded(x):
        k = x // 1
        return x - k if k % 2 == 0 else 1 - (x - k)

    levels = sorted({folded(x) for x in profile} - {0, 1})
    denominator = len(profile) + 1
    result = []
    for x in profile:
        k, t = x // 1, folded(x)
        if t not in (0, 1):
            t = Q(bisect_left(levels, t) + 1, denominator)
        result.append(k + (t if k % 2 == 0 else 1 - t))
    return tuple(result)


def check_compression():
    sites = (0, 1, 2, 3, 4)
    choices = tuple(map(Q, ('0', '1/9', '2/3', '1', '4/3', '17/9', '19/9', '3', '31/9', '4')))
    count = 0
    ties = set()
    for m in (2, 3, 4):
        for prof in combinations_with_replacement(choices, m):
            new = compress(prof)
            assert all(((m + 1) * s).denominator == 1 for s in new)
            for i in range(m):
                before = move_table(sites, sites[-1], prof, i, None)
                after = move_table(sites, sites[-1], new, i, None)
                assert before == after
                current, menu = after
                for row in menu:
                    ties.update(v.denominator for v in row if v)
                # Every continuum response row occurs on the doubled response grid.
                opp = new[:i] + new[i + 1:]
                radii = []
                for p in sites:
                    ds = [abs(p - s) for s in opp]
                    radii.append((p, min(ds), ds.count(min(ds))))
                grid_menu = {shares(Q(j, 2 * (m + 1)), radii)
                             for j in range(2 * (m + 1) * sites[-1] + 1)}
                assert grid_menu == menu
                count += 1
    print(f'Co-location compression: {count} complete unilateral vote-share menus '
          f'preserved; observed tie multiplicities={sorted(ties)}.')


def forms_for_two(sites, end, delta):
    # An affine form is (coefficient of x, coefficient of y, constant).
    forms = {(0, 0, 0), (0, 0, end)}
    for a, b in ((1, 0), (0, 1)):
        forms.add((a, b, 0))
        for p in sites:
            forms.add((-a, -b, 2 * p))
        if delta is not None:
            forms.update(((a, b, -delta), (a, b, delta)))
    return sorted(forms)


def arrangement_samples_2d(forms, end):
    # Sample each arrangement face by a signed rank perturbation of a vertex.
    lines = set()
    for f, g in combinations(forms, 2):
        a, b, c = (u - v for u, v in zip(f, g))
        first = a or b
        if first:
            lines.add((Q(a, first), Q(b, first), Q(c, first)))
    vertices = set()
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        det = a * e - d * b
        if det:
            x, y = (b * f - e * c) / det, (c * d - a * f) / det
            if 0 <= x <= end and 0 <= y <= end:
                vertices.add((x, y))
    samples = set()
    for x, y in vertices:
        step = Q(1, 12 * lcm(x.denominator, y.denominator))
        for i, j in product(range(-2, 3), repeat=2):
            u, v = x + step * i, y + step * j
            if 0 <= u <= end and 0 <= v <= end:
                samples.add((u, v))
    return vertices, samples


def check_arrangement():
    end, sites, delta = 4, (0, 1, 3, 4), 1
    forms = forms_for_two(sites, end, delta)
    vertices, samples = arrangement_samples_2d(forms, end)

    def signature(x, y):
        values = [a * x + b * y + c for a, b, c in forms]
        ranks = {v: i for i, v in enumerate(sorted(set(values)))}
        return tuple(ranks[v] for v in values)

    represented = {signature(x, y) for x, y in samples}
    mesh = [Q(i, 12) for i in range(12 * end + 1)]
    mesh_faces = {signature(x, y) for x, y in product(mesh, repeat=2)}
    assert represented == mesh_faces
    # Test the same finite algorithm on a binary-coordinate domain.
    far = 10**18 + 3
    large_sites = (0, 1, far - 1, far)
    forms = forms_for_two(large_sites, far, 1)
    large_vertices, large_samples = arrangement_samples_2d(forms, far)
    large_profile = (Q(1), Q(far - 1))
    assert large_profile in large_samples
    assert regrets(large_sites, (1, 2, 2, 1), large_profile, Q(1)) == (0, 0)
    print(f'Fixed-m arrangement: {len(vertices)} vertices, {len(represented)} face '
          f'signatures; independent 1/12 mesh agrees (m=2, R=4, delta=1).')
    print(f'Binary-span test: R={far}, {len(large_vertices)} vertices, '
          f'{len(large_samples)} samples, certified regret 0.')


def tent_cdf(x, left, width, amplitude=Q(1, 2)):
    """Integrate the continuous, piecewise-linear density on one hidden cell."""
    if not left < x < left + width:
        return x
    heights = (Q(0), -amplitude, Q(0), amplitude, Q(0))
    step = width / 4
    excess = Q(0)
    for k, (a, b) in enumerate(zip(heights, heights[1:])):
        length = max(Q(0), min(step, x - left - k * step))
        excess += a * length + (b - a) * length**2 / (2 * step)
    return x + excess


def density_game_regret(profile, cdf, knots):
    """Maximize the entrant's payoff on every quadratic piece and at every tie."""
    gains = []
    for i, old in enumerate(profile):
        opponents = profile[:i] + profile[i + 1:]
        occupied = sorted(set(opponents))

        def gap_payoff(z, left, right):
            lo = Q(0) if left is None else (left + z) / 2
            hi = Q(1) if right is None else (right + z) / 2
            return cdf(hi) - cdf(lo)

        def payoff_at(z):
            left = max((s for s in occupied if s < z), default=None)
            right = min((s for s in occupied if s > z), default=None)
            return gap_payoff(z, left, right) / (1 + opponents.count(z))

        borders = sorted({Q(0), Q(1), *occupied})
        best = max(payoff_at(z) for z in borders)
        for lo, hi in zip(borders, borders[1:]):
            left = lo if lo in occupied else None
            right = hi if hi in occupied else None
            changes = {lo, hi}
            for s in (left, right):
                if s is not None:
                    changes.update(2 * k - s for k in knots if lo < 2 * k - s < hi)
            cuts = sorted(changes)
            for u, v in zip(cuts, cuts[1:]):
                f0 = gap_payoff(u, left, right)
                f1 = gap_payoff(v, left, right)
                fm = gap_payoff((u + v) / 2, left, right)
                best = max(best, f0, f1)
                # On this piece use normalized coordinate t in [0,1].
                quadratic = 2 * (f0 + f1 - 2 * fm)
                linear = f1 - f0 - quadratic
                if quadratic < 0:
                    vertex = -linear / (2 * quadratic)
                    if 0 < vertex < 1:
                        best = max(best, f0 + vertex * (linear + quadratic * vertex))
        gains.append(best - payoff_at(old))
    return max(gains)


def check_quantile_discrepancy():
    k = 8
    atoms = tuple(Q(2 * j + 1, 2 * k) for j in range(k))
    endpoints = [Q(i, 2 * k) for i in range(2 * k + 1)]
    worst = Q(0)
    for a, b in combinations_with_replacement(endpoints, 2):
        for closed_left, closed_right in product((False, True), repeat=2):
            count = sum((t > a or (closed_left and t == a)) and
                        (t < b or (closed_right and t == b)) for t in atoms)
            worst = max(worst, abs(Q(count, k) - (b - a)))
    assert worst == Q(1, k)
    print(f'Quantile surrogate: sharp interval discrepancy {worst} for K={k}, '
          'including open, closed and singleton intervals.')


def check_density_profiles():
    left, width = Q(5, 16), Q(1, 16)
    knots = tuple(left + i * width / 4 for i in range(5))
    cache = {}

    def cdf(x):
        if x not in cache:
            cache[x] = tent_cdf(x, left, width)
        return cache[x]

    canonical = (Q(1, 4), Q(1, 4), Q(3, 4), Q(3, 4))
    assert density_game_regret(canonical, lambda x: x, ()) == 0
    assert density_game_regret(canonical, cdf, knots) == Q(1, 128)
    choices = tuple(map(Q, ('0', '1/4', '11/32', '7/16', '1/2', '3/4', '1')))
    count = 0
    for prof in combinations_with_replacement(choices, 4):
        regret = density_game_regret(prof, cdf, knots)
        a, b, c, d = prof
        assert max(b - a, d - c) <= 4 * regret
        assert max(abs(b - Q(1, 4)), abs(c - Q(3, 4))) <= 34 * regret
        assert regret > Q(1, 8192)
        count += 1
    print(f'Piecewise-quadratic best replies: {count} continuous-game profiles; '
          'paired regret is exactly 0 under uniform and 1/128 under the perturbation.')


def check_hidden_density():
    count = 64
    width = Q(1, 16 * count)
    epsilon = Q(1, 8192 * count)
    transcript = [Q(0), Q(1), Q(1, 4), Q(1, 2), Q(3, 4)]
    # Valid uniform Cut inputs and outputs, with a probe in some cell interiors.
    cuts = [(Q(5, 16) + (4 * i + Q(1, 3)) * width, Q(1, 8)) for i in range(12)]
    for z, v in cuts:
        transcript.extend((z, z + v))
    coarse_left, coarse_width = Q(5, 16), Q(1, 16)
    assert all(tent_cdf(t, coarse_left, coarse_width) == t
               for t in (Q(1, 4), Q(1, 2), Q(3, 4)))
    coarse_gain = (tent_cdf(Q(19, 32), coarse_left, coarse_width)
                   - tent_cdf(Q(11, 32), coarse_left, coarse_width) - Q(1, 4))
    assert coarse_gain == Q(1, 128)
    print(f'Quartile counterexample: deviation to 7/16 earns {Q(1, 4) + coarse_gain} vs 1/4.')
    assert Q(1, 32)**2 == width
    for power in (Q(1, 32), width):  # width**alpha for alpha=1/2 and 1
        amplitude = power / 4
        mid = Q(5, 16) + width / 2
        assert mid - tent_cdf(mid, Q(5, 16), width, amplitude) == width * power / 16
    hidden = 0
    for i in range(count):
        left = Q(5, 16) + i * width
        mid = left + width / 2
        bump = width / 8
        assert tent_cdf(mid, left, width) == mid - bump
        z = 2 * mid - Q(1, 4)
        assert (Q(1, 4) + z) / 2 == mid
        right = (Q(3, 4) + z) / 2
        assert tent_cdf(right, left, width) - tent_cdf(mid, left, width) == Q(1, 4) + bump
        assert 34 * epsilon < Q(1, 8) and bump == 64 * epsilon
        assert bump - 51 * epsilon > epsilon
        if any(left < t < left + width for t in transcript):
            continue
        assert all(tent_cdf(t, left, width) == t for t in transcript)
        assert all(tent_cdf(z + v, left, width) - tent_cdf(z, left, width) == v
                   for z, v in cuts)
        hidden += 1
    assert hidden == count - len(cuts)
    print(f'Continuous oracle: {count} rational hidden cells, width={width}, '
          f'CDF deficit={width / 8}, epsilon={epsilon}; '
          f'{hidden} preserve the sample transcript.')
    print(f'Four-player witness: canonical entry payoff={Q(1, 4) + width / 8}; '
          f'stability lower bound on gain={width / 8 - 51 * epsilon} > {epsilon}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all certificate assertions are checked.')
    check_hidden_density()
    check_density_profiles()
    check_quantile_discrepancy()
    check_vacancies()
    check_family()
    check_compression()
    check_arrangement()
