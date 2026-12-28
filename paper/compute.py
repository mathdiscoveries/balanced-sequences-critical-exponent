"""Exact replay of the numbers that the paper prints through value macros.

Balanced-sequence repetition thresholds RTB(7) = 6/5, RTB(9) = 8/7 and
RTB(10) = 9/8. Integer and Fraction arithmetic only: no float enters any
word, floor, comparison or count. The slopes, the colouring words and the scan
parameters are inputs. The residue periods, cut partitions and level
inequalities of the upper bound are checked in Lean, not here. The Section 1
box runs verbatim, line for line, inside `instant_box`.
"""

# Standard Library
from fractions import Fraction
from math import gcd
from math import isqrt

# First Party
from ouropen_emit import Emitter

# Definition 12 and Table 2: alpha_d = (p + s sqrt(D)) / r and the periodic
# colouring words y_d, y'_d written as digit strings (letters 0 to 9).
WITNESS_SPECS = {
    7: ((11, -1, 10, 37), '56', '012304210324'),
    9: ((41, -2, 2, 239), '01', '253647283546273845263748'),
    10: ((7, 1, 5, 22), '01234', '56789'),
}
# Complement 1 - (63 - sqrt 10)/107 of the slope that Table 1 of
# Rampersad, Shallit and Vandomme prints for x_7: the frequency of the
# zeros of the source Sturmian word.
CONTROL_X7_ALPHA = (44, 1, 10, 107)
# Rational enclosures lo / prec < alpha_d < hi / prec proved in Lean
# (alpha7_bounds, alpha9_bounds, alpha10_bounds).
ENCLOSURES = {
    7: (211, 212, 1000),
    9: (1597, 1598, 10000),
    10: (419, 420, 1000),
}
# Attaining factors (v7_attains, v9_attains, v10_attains): start, length,
# period.
ATTAIN = {7: (0, 6, 5), 9: (0, 8, 7), 10: (4, 9, 8)}
# Finite scan parameters (inputs, printed through input_param values).
SCAN_STARTS = 20000
SCAN_PERIODS = 600
BALANCE_LETTERS = 3000
BALANCE_WINDOW = 150
PREFIX_LEN = 16
SCAN_MARGIN = 200
# The five longest words for d = 5 listed by Baranwal and Shallit, Sec. 4.
BARANWAL_SHALLIT_LONGEST = [
    '01203104120130410213014021031401203104120130',
    '01203240210320421023042012302401203240210320',
    '01230240120324021032042102304201230240120324',
    '01231421023124102132412013214201231421023124',
    '01231430132143103213410312341301231430132143',
]


def instant_box():
    """Section 1 box, verbatim line for line, returning its prefix of v_7."""
    from math import isqrt
    f = lambda m: (11*m - isqrt(10*m*m) - 1) // 37
    u = [f(n + 2) - f(n + 1) for n in range(4000)]
    y, z = [5, 6], [0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4]
    v, a = [], 0
    for n, t in enumerate(u):
        v.append(y[a % 2] if t else z[(n - a) % 12]); a += t
    assert v[:6] == [0, 1, 2, 5, 3, 0]  # period 5: 6/5
    assert all(v[i:i+p//5+1] != v[i+p:i+p+p//5+1]
               for p in range(1, 400) for i in range(3000))
    return v


def witness(d):
    alpha, ys, y2s = WITNESS_SPECS[d]
    return alpha, [int(c) for c in ys], [int(c) for c in y2s]


def floor_mul(m, alpha):
    """Exact floor(m * alpha) for alpha = (p + s sqrt(D)) / r and m >= 0."""
    p, s, D, r = alpha
    if m == 0:
        return 0
    root = isqrt(s * s * m * m * D)
    whole = root if s > 0 else -root - 1
    return (m * p + whole) // r


def sturmian(n, alpha):
    """First n letters of u_alpha; True is the letter a (Definition 11)."""
    fl = [floor_mul(m, alpha) for m in range(1, n + 2)]
    return [fl[k + 1] - fl[k] == 1 for k in range(n)]


def colour(u, y, y2):
    out, ia, ib = [], 0, 0
    for t in u:
        if t:
            out.append(y[ia % len(y)])
            ia += 1
        else:
            out.append(y2[ib % len(y2)])
            ib += 1
    return out


def build_word(alpha, y, y2, n):
    return colour(sturmian(n, alpha), y, y2)


def _cf_step(a, b, D, c):
    """One partial quotient of (a + b sqrt(D)) / c and the next state."""
    if c < 0:
        a, b, c = -a, -b, -c
    root = isqrt(b * b * D)
    whole = root if b > 0 else -root - 1
    k = (a + whole) // c
    a -= k * c
    a, b, c = c * a, -c * b, a * a - b * b * D
    g = gcd(gcd(a, b), c)
    a, b, c = a // g, b // g, c // g
    if c < 0:
        a, b, c = -a, -b, -c
    return k, (a, b, c)


def surd_cf_periodic(a, b, D, c):
    """Exact continued fraction of a quadratic surd as (preperiod, period).

    The state (a, b, c) of the complete quotient is normalized with c > 0
    and gcd 1, so the expansion is periodic from the first repeated state.
    """
    g = gcd(gcd(a, b), c)
    a, b, c = a // g, b // g, c // g
    if c < 0:
        a, b, c = -a, -b, -c
    seen, terms, state = {}, [], (a, b, c)
    while state not in seen:
        seen[state] = len(terms)
        k, state = _cf_step(state[0], state[1], D, state[2])
        terms.append(k)
    start = seen[state]
    return terms[:start], terms[start:]


def cf_tex(pre, per):
    head = ','.join(str(k) for k in pre[1:])
    body = ','.join(str(k) for k in per)
    sep = ',' if head else ''
    return '[%d;%s%s\\overline{%s}]' % (pre[0], head, sep, body)


def surd_tex(alpha):
    p, s, D, r = alpha
    sign = '+' if s > 0 else '-'
    coef = '' if abs(s) == 1 else str(abs(s))
    return '(%d%s%s\\sqrt{%d})/%d' % (p, sign, coef, D, r)


def slope_of(alpha):
    """The ratio alpha / (1 - alpha) as a surd (a, b, D, c)."""
    p, s, D, r = alpha
    a = p * (r - p) + s * s * D
    b = s * (r - p) + p * s
    c = (r - p)**2 - s * s * D
    g = gcd(gcd(a, b), c)
    return a // g, b // g, D, c // g


def alpha_in_interval(alpha, lo, hi, prec):
    """Exact test of lo / prec < alpha < hi / prec."""
    p, s, D, r = alpha
    for q, strict_less in ((lo, True), (hi, False)):
        lhs = q * r - p * prec
        rhs2 = s * s * prec * prec * D
        if s > 0:
            below = lhs < 0 or lhs * lhs < rhs2
        else:
            below = lhs < 0 and lhs * lhs > rhs2
        if below != strict_less:
            return False
    return True


def has_period(v, i, L, p):
    return 0 < p <= L and all(v[i + k] == v[i + k + p] for k in range(L - p))


def make_masks(v, d):
    masks = [0] * d
    for i, c in enumerate(v):
        masks[c] |= 1 << i
    return masks


def longest_run_masks(masks, n, p, starts):
    """Longest run at distance p among runs starting below `starts`.

    Returns (length, cut), where cut records a run reaching the end of the
    prefix, which would make the measured length a lower bound only.
    """
    last = n - p
    if last <= 0 or starts <= 0:
        return 0, False
    eq = 0
    for m in masks:
        eq |= m & (m >> p)
    eq &= (1 << last) - 1
    if not eq:
        return 0, False
    active = eq & ~(eq << 1) & ((1 << min(starts, last)) - 1)
    length, cut = 0, False
    end_bit = 1 << (last - 1)
    while active:
        length += 1
        if active & end_bit:
            cut = True
        active = (active << 1) & eq
    return length, cut


def scan_word(d, v, n_starts, n_periods):
    """Largest run ratio r / p over p <= n_periods and its attaining pairs."""
    masks = make_masks(v, d)
    ties, worst = [], Fraction(0)
    for per in range(1, n_periods + 1):
        run, cut = longest_run_masks(masks, len(v), per, n_starts)
        if cut:
            raise AssertionError(('run reaches end of prefix', d, per))
        ratio = Fraction(run, per)
        if ratio > worst:
            worst, ties = ratio, [(per, run)]
        elif ratio == worst:
            ties.append((per, run))
    return worst, ties


def balance_spread(v, d, wmax):
    """Largest spread of a letter count over windows of length 1 to wmax."""
    worst, n = 0, len(v)
    for c in range(d):
        pre = [0]
        for x in v:
            pre.append(pre[-1] + (x == c))
        for m in range(1, wmax + 1):
            counts = [pre[s + m] - pre[s] for s in range(n - m + 1)]
            worst = max(worst, max(counts) - min(counts))
    return worst


def constant_gaps(tab):
    """Map each letter of a periodic table to (gap, residue), or None."""
    out, n = {}, len(tab)
    for c in sorted(set(tab)):
        pos = [k for k, x in enumerate(tab) if x == c]
        g = n // len(pos)
        if n % len(pos) or any(k % g != pos[0] % g for k in pos):
            return None
        out[c] = (g, pos[0] % g)
    return out


def grow_tree(d, num, den, max_nodes=20000):
    """Depth-first search of the tree T_d of Section 3.1.

    T_d holds the finite words over d letters, named in order of earliest
    appearance, that are balanced and have every exponent L/p of every
    factor strictly below num/den. Returns the number of words of each
    length and the counts of Table 3; `cert` counts the nodes of the Lean
    certificate (all members including the empty word, plus each rejected
    extension by a letter outside the last d - 2 letters).
    """
    by_len, w = {}, []
    st = dict(leaves=0, longest=0, n_longest=0, cert=0, top=[])
    lo, hi = [None], [None]

    def visit(used):
        n = len(w)
        by_len[n] = by_len.get(n, 0) + 1
        st['cert'] += 1
        if st['cert'] > max_nodes:
            raise AssertionError(('tree exceeds node cap', d))
        kids = 0
        recent = set(w[-(d - 2):]) if d > 2 else set()
        for c in range(min(used + 1, d)):
            w.append(c)
            n1 = n + 1
            ok = True
            for p in range(1, n1):
                if w[n - p] == c:
                    run = 1
                    while run < n1 - p and w[n - run] == w[n - run - p]:
                        run += 1
                    if (run + p) * den >= num * p:
                        ok = False
                        break
            if not ok:
                w.pop()
                if c not in recent:
                    st['cert'] += 1
                continue
            cnt = [0] * d
            changes = []
            lo.append(None)
            hi.append(None)
            for m in range(1, n1):
                cnt[w[n1 - m]] += 1
                rl, rh = lo[m], hi[m]
                for x in range(d):
                    k = cnt[x]
                    if k < rl[x]:
                        if rh[x] - k > 1:
                            ok = False
                            break
                        changes.append((m, x, rl[x], rh[x]))
                        rl[x] = k
                    elif k > rh[x]:
                        if k - rl[x] > 1:
                            ok = False
                            break
                        changes.append((m, x, rl[x], rh[x]))
                        rh[x] = k
                if not ok:
                    break
            if ok:
                cnt[w[0]] += 1
                lo[n1] = cnt[:]
                hi[n1] = cnt[:]
                kids += 1
                visit(max(used, c + 1))
            lo.pop()
            hi.pop()
            for m, x, ol, oh in reversed(changes):
                lo[m][x] = ol
                hi[m][x] = oh
            w.pop()
            if not ok and c not in recent:
                st['cert'] += 1
        if kids == 0:
            st['leaves'] += 1
            if n > st['longest']:
                st['longest'], st['n_longest'] = n, 1
                st['top'] = [''.join(map(str, w))]
            elif n == st['longest']:
                st['n_longest'] += 1
                st['top'].append(''.join(map(str, w)))

    visit(0)
    return by_len, st


def tex_letters(seq):
    return '\\,'.join(str(x) for x in seq)


def tex_pairs(pairs):
    return ',\\,'.join('(%d,%d)' % pr for pr in pairs)


def main():
    e = Emitter()

    # Section 1 box: run it verbatim, then re-check its claims directly.
    box = instant_box()
    v7_box = build_word(*witness(7), len(box))
    e.check('box_equals_v7_prefix', box == v7_box)
    e.check('box_initial_factor', has_period(box, 0, 6, 5))
    masks = make_masks(box, 7)
    top = Fraction(0)
    for per in range(1, len(box)):
        run, _ = longest_run_masks(masks, len(box), per, len(box))
        top = max(top, Fraction(run, per))
    e.emit('box_max_exp', 1 + top,
           note='Largest exponent of any factor inside the box prefix of v_7')
    e.check('box_max_exp_is_threshold', 1 + top == Fraction(6, 5))

    # Table 2: slopes, continued fractions, constant gaps, enclosures.
    gaps = {}
    for d in (7, 9, 10):
        alpha, y, y2 = witness(d)
        p, s, D, r = alpha
        pre, per = surd_cf_periodic(p, s, D, r)
        e.emit('alpha%d' % d, surd_tex(alpha), tex=surd_tex(alpha),
               note='input_param: slope alpha_%d of Definition 12' % d)
        e.emit('cf%d' % d, cf_tex(pre, per), tex=cf_tex(pre, per),
               note='Exact continued fraction of alpha_%d' % d)
        gy, gy2 = constant_gaps(y), constant_gaps(y2)
        e.check('gaps_exist_%d' % d, gy is not None and gy2 is not None)
        e.check('letters_split_%d' % d,
                not (set(gy) & set(gy2))
                and sorted(set(gy) | set(gy2)) == list(range(d)))
        gaps[d] = sorted({g for g, _ in list(gy.values())
                          + list(gy2.values())})
        e.emit('gaps%d' % d, ', '.join(str(g) for g in gaps[d]),
               note='Constant gaps of the letters of y_%d and yprime_%d'
               % (d, d))
        lo_, hi_, prec = ENCLOSURES[d]
        e.check('enclosure_%d' % d, alpha_in_interval(alpha, lo_, hi_, prec))
        pref = build_word(alpha, y, y2, PREFIX_LEN)
        e.emit('prefix%d' % d, ''.join(map(str, pref)),
               tex=tex_letters(pref) + '\\,\\cdots',
               note='Initial letters of v_%d' % d)
        start, length, period = ATTAIN[d]
        word = build_word(alpha, y, y2, start + length + 2)
        e.check('attain_%d' % d,
                has_period(word, start, length, period)
                and not any(has_period(word, start, length, q)
                            for q in range(1, period))
                and Fraction(length, period) == Fraction(d - 1, d - 2))
        e.emit('attain%d' % d,
               ''.join(map(str, word[start:start + length])),
               tex=tex_letters(word[start:start + length]),
               note='Attaining factor of v_%d' % d)

    # Slope ratio of v_9 against the pattern of issue 13004 at t = 3.
    a9, b9, d9, c9 = slope_of(witness(9)[0])
    pre9, per9 = surd_cf_periodic(a9, b9, d9, c9)
    t = 3
    e.check('v9_matches_t3_pattern',
            pre9 == [0, t + 2, t] and per9 == [t - 2, t + 1])
    e.emit('cf9ratio', cf_tex(pre9, per9), tex=cf_tex(pre9, per9),
           note='Continued fraction of alpha_9 / (1 - alpha_9)')

    # Section 4 scans: balance, longest runs, and the x_7 control slope.
    e.emit('scan_starts', SCAN_STARTS, note='input_param: starts scanned')
    e.emit('scan_periods', SCAN_PERIODS, note='input_param: periods scanned')
    e.emit('balance_letters', BALANCE_LETTERS,
           note='input_param: letters in the balance check')
    e.emit('balance_window', BALANCE_WINDOW,
           note='input_param: longest window in the balance check')
    n_build = SCAN_STARTS + SCAN_PERIODS + SCAN_MARGIN
    for d in (7, 9, 10):
        v = build_word(*witness(d), n_build)
        e.check('balance_%d' % d,
                balance_spread(v[:BALANCE_LETTERS], d, BALANCE_WINDOW) == 1)
        worst, ties = scan_word(d, v, SCAN_STARTS, SCAN_PERIODS)
        e.check('scan_bound_%d' % d, worst == Fraction(1, d - 2))
        e.emit('ties%d' % d, tex_pairs(ties), tex=tex_pairs(ties),
               note='Pairs (p, r) with r / p = 1 / (d - 2) for v_%d' % d)
    _, y7, y27 = witness(7)
    vx = build_word(CONTROL_X7_ALPHA, y7, y27, n_build)
    worst, ties = scan_word(7, vx, SCAN_STARTS, SCAN_PERIODS)
    e.check('control_single_tie', len(ties) == 1)
    e.emit('x7alpha', surd_tex(CONTROL_X7_ALPHA),
           tex=surd_tex(CONTROL_X7_ALPHA),
           note='input_param: frequency of source zeros, the complement of '
                'the x_7 slope (63 - sqrt 10)/107 printed by '
                'Rampersad et al.')
    e.emit('ctrl_ratio', worst, note='Largest r / p for the x_7 slope')
    e.emit('ctrl_period', ties[0][0], note='Only period attaining it')
    e.emit('ctrl_exp', 1 + worst,
           note='Exponent of the x_7-slope control word in the scan')
    e.check('control_is_listed_value', 1 + worst == Fraction(5, 4))

    # Table 3 and Figure 3: the trees T_d, and the d = 5 calibration.
    for d in (7, 9, 10):
        by_len, st = grow_tree(d, d - 1, d - 2)
        words = sum(k for n, k in by_len.items() if n > 0)
        e.check('tree_profile_%d' % d,
                max(by_len) == st['longest'] and st['longest'] + 1
                not in by_len)
        e.emit('tree%d_words' % d, words, note='Non-empty words of T_%d' % d)
        e.emit('tree%d_leaves' % d, st['leaves'], note='Leaves of T_%d' % d)
        e.emit('tree%d_longest' % d, st['longest'],
               note='Longest word length in T_%d' % d)
        e.emit('tree%d_nlongest' % d, st['n_longest'],
               note='Number of longest words in T_%d' % d)
        e.emit('tree%d_nodes' % d, st['cert'],
               note='Nodes of the Lean certificate for T_%d' % d)
        e.emit('tree%d_empty' % d, st['longest'] + 1,
               note='Earliest empty length of T_%d' % d)
    _, cal = grow_tree(5, 3, 2)
    e.check('calibration_words',
            sorted(cal['top']) == sorted(BARANWAL_SHALLIT_LONGEST))
    e.emit('cal5_longest', cal['longest'],
           note='Longest words for d = 5 at bound 3/2')
    e.emit('cal5_count', cal['n_longest'],
           note='Number of longest words for d = 5 at bound 3/2, letters '
                'named in order of first appearance')
    e.save()


if __name__ == '__main__':
    main()
