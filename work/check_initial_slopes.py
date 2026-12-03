"""Enclose the fixed initial profile and two material derivatives in round 6."""

from bisect import bisect_left, bisect_right
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR


down = Context(prec=36, rounding=ROUND_FLOOR)
up = Context(prec=36, rounding=ROUND_CEILING)


class I:
    def __init__(self, lo, hi=None):
        self.lo = D(lo)
        self.hi = self.lo if hi is None else D(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        b = interval(other)
        return I(down.add(self.lo, b.lo), up.add(self.hi, b.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        b = interval(other)
        pairs = [(a, v) for a in (self.lo, self.hi) for v in (b.lo, b.hi)]
        return I(min(down.multiply(a, v) for a, v in pairs),
                 max(up.multiply(a, v) for a, v in pairs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = interval(other)
        assert b.lo > 0 or b.hi < 0
        return self * I(down.divide(D(1), b.hi), up.divide(D(1), b.lo))

    def __rtruediv__(self, other):
        return interval(other) / self

    def exp(self):
        # Decimal.exp and sqrt are correctly rounded to nearest. Widen one ulp.
        return I(down.next_minus(down.exp(self.lo)), up.next_plus(up.exp(self.hi)))

    def sqrt(self):
        assert self.lo > 0
        return I(down.next_minus(down.sqrt(self.lo)), up.next_plus(up.sqrt(self.hi)))


def interval(value):
    return value if isinstance(value, I) else I(value)


def inside(name, enclosure, lower, upper):
    assert D(lower) < enclosure.lo <= enclosure.hi < D(upper), (name, enclosure.lo, enclosure.hi)
    print(f'{name}: ({lower}, {upper})')


g = I(25) / 18 * (I(12) / 5).sqrt()
d = I(10) / 3
h = I('0.5').sqrt()


def weight(z):
    return (d*z*z - g*z).exp() / z


def bump_prime(s):
    t = 1 / (1 - s*s)
    return (-2)*s*t*t*(-t).exp()


peak = 1 / I(3).sqrt().sqrt()
max_prime = -bump_prime(peak)
e_inv = I(-1).exp()
M = 2 * e_inv * max_prime


def bump_slope_cell(s):
    if s.lo >= 1 or s.hi <= -1:
        return I(0)
    # The global extremum bounds the edge cells without singular denominators.
    if s.hi >= 1:
        assert s.lo >= 0
        return I(max_prime.hi.copy_negate(), 0)
    if s.lo <= -1:
        assert s.hi <= 0
        return I(0, max_prime.hi)
    return bump_prime(s)


def descending_integral(n):
    """Bounds at z_j=1-j/n of the primitive from z_j to 1."""
    totals = [I(0)]
    for j in range(3*n//4):
        cell = I((I(1) - I(j+1)/n).lo, (I(1) - I(j)/n).hi)
        totals.append(totals[-1] + weight(cell)/n)
    return totals


def check():
    lower_j = (1-h)*weight((1+h)/2)
    upper_j = (1-h)*(weight(h)+weight(I(1)))/2
    lower_left = (h-I('.25')) * weight((h+I('.25'))/2)
    assert lower_j.lo > D('.62') and upper_j.hi < D('.72') < D('.73') < lower_left.lo
    assert max(weight(I('.25')).hi, weight(h).hi) < D('2.9')
    assert (I(768)/49 * (-I(23)/7).exp()).lo > D('.5')
    assert (4*I(-3).exp()).hi < D('.2')
    print('Profile inequalities: PASS')

    # Four trapezoids and a stationary point suffice for the analytic sign proof.
    width = (1-h)/4
    panel_sum = sum((weight(h+i*width) + weight(h+(i+1)*width))*width/2
                    for i in range(4))
    minimum_at = (g+(g*g+8*d).sqrt())/(4*d)
    assert panel_sum.hi < D('.656') and weight(minimum_at).lo > D('1.51')
    assert M.hi < (I(2)/3).lo
    assert (h-I('.2')*I('.438')).lo > I('.375').sqrt().hi
    lower_k = 2*I('.62')*(-g-d).exp()
    assert (I('.4')*lower_k*((I('1.30')*g).exp()+(I('1.47')*g).exp())).lo > D('.080')
    assert (I('.4')*(-I(5)/3).exp()).hi < D('.076')
    wing = I('-.6')
    t = 1/(1-wing*wing)
    minus_second = -t*t*((2*t-3)*(2*t-3)-3)*(-t).exp()
    assert (minus_second*e_inv/(2*(1+M))).lo > D('.175')
    assert (bump_prime(wing)*e_inv/(2*(1+M))).lo > D('.070')
    print('Two-wing analytic sign inequalities: PASS')

    n = 8192
    totals = descending_integral(n)
    grid = [1 - D(j)/n for j in range(len(totals))]  # exact dyadics
    left = int(down.multiply(1-h.hi, D(n)))
    right = int(up.multiply(1-h.lo, D(n))) + 1
    assert grid[right] <= h.lo <= h.hi <= grid[left]
    J = I(totals[left].lo, totals[right].hi)
    k = 2 * (-g-d).exp() * J
    low = [w.lo for w in totals]
    high = [w.hi for w in totals]

    def profile_z(depth):
        target = depth * J
        j_lo = bisect_right(high, target.lo) - 1
        j_hi = bisect_left(low, target.hi)
        assert 0 <= j_lo <= j_hi < len(grid)
        return I(grid[j_hi], grid[j_lo])

    # Use monotonicity of H(l)=integral_0^l exp(-d v)/(1-v) dv for inversion.
    n_l = 8000
    H = [I(0)]
    for j in range(9*n_l//10):
        cell = I(D(j)/n_l, D(j+1)/n_l)
        H.append(H[-1] + (-d*cell).exp()/(1-cell)/n_l)
    h_low, h_high = [w.lo for w in H], [w.hi for w in H]

    source = I(0)
    wing_values = {}
    steps = 2000
    right_wing, left_wing = 6*steps//5, 9*steps//5
    for j in range(1, left_wing+1):
        depth = I(D(j-1)/steps, D(j)/steps)
        s = 3 - 2*depth
        u = 1 + profile_z(depth) + bump_slope_cell(s)*e_inv/(4*(1+M))
        source = source + k*(g*u).exp()/steps
        if j not in (right_wing, left_wing):
            continue
        j_lo = bisect_right(h_high, source.lo)-1
        j_hi = bisect_left(h_low, source.hi)
        assert 0 <= j_lo <= j_hi < len(H)
        progress = I(D(j_lo)/n_l, D(j_hi)/n_l)
        depth = I(D(j)/steps)
        s = 3 - 2*depth
        z = profile_z(depth)
        t = 1/(1-s*s)
        second = t*t*((2*t-3)*(2*t-3)-3)*(-t).exp()
        u = 1+z+bump_prime(s)*e_inv/(4*(1+M))
        slope = J/weight(z)+second*e_inv/(2*(1+M))
        curvature = -bump_prime(s)*e_inv/(2*(1+M))
        reaction = k*(1-progress)*(g*u+d*progress).exp()
        rx = reaction*(g*slope-reaction*(d-1/(1-progress)))
        forcing = curvature-rx/2
        growth = slope*slope+forcing
        print(f'x = {-D(j)/steps}')
        if j == right_wing:
            bounds = [('.59','.62'), ('.24','.26'), ('.02','.06'), ('.08','.12')]
        else:
            bounds = [('.83','.86'), ('.16','.18'), ('-.30','-.23'), ('-.28','-.20')]
        for name, value, (lo, hi) in zip(('lambda','u_x','u_yy - R_x/2','D_t(-u_x)'),
                                         (progress,slope,forcing,growth), bounds):
            inside(name, value, lo, hi)
        wing_values[depth.lo] = dict(k=k, u=u, p=slope, progress=progress,
                                     u_yy=curvature, R=reaction, F=forcing, dm=growth)
    return wing_values


if __name__ == '__main__':
    check()
