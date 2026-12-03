"""Rational bounds for the two-footpoint action and reaction loss."""

from fractions import Fraction as F


def exp_bounds(x):
    """Bound exp(x) for 0 <= x < 32 by a Taylor sum and geometric tail."""
    assert 0 <= x < 32
    term = total = F(1)
    for n in range(1, 33):
        term *= x / n
        total += term
    tail = term * x / 33 / (1 - x / 34)
    return total, total + tail


N, time, g, operator_bound = 1024, F(1, 14), F(12, 5), F(78, 1000)
assert F(".103") ** 2 < 2 * operator_bound**2
assert exp_bounds(F(7, 3))[0] > 10 and exp_bounds(F(10, 3))[1] < 29
lip = g + F(1, 3) * 29 * (2 * g) * operator_bound
assert lip < F("6.1")
initial = F(".025") * 4 / (16 * N * exp_bounds(F(2))[0])
energy = initial * exp_bounds(2 * F("6.1") * time)[1]
loss = (g * g / 2) * time * exp_bounds(g * time)[1] * energy
plateau = 1 / (16 * N * exp_bounds(F(3))[1])
kinetic = 1 / (4 * time * N**2)
assert energy < F(".000002") and loss < F(".00000049")
assert plateau > F(".00000303") and kinetic > F(".00000333")
assert min(plateau, kinetic) - loss > F(".0000025")
assert F(".0000025") ** 2 / F("3.6") > F("1.73e-12")
assert F("1.600") - F("1.50343") > (F("2.2") - 1) * time
print("R49: source, moving strip, action, potential and tube bounds verified.")
