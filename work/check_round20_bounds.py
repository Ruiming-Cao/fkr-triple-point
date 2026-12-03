"""Outward enclosures for the row variation and channel energy estimates."""

from check_initial_slopes import I, d, e_inv, g, h, max_prime, weight
from check_two_compressions import greater, smaller


def bound_reaction_curvature():
    # w=-log(1-lambda). I'(w)=exp[-d(1-exp(-w))] is decreasing.
    step = I(1) / 128
    upper_integral = I(0)
    peak = I(0).hi
    for j in range(20 * 128):
        left = j * step
        right = (j + 1) * step
        tail = (-I(left.lo, right.hi)).exp()
        upper_integral += step * (-d * (1 - (-left).exp())).exp()
        curvature = tail * (d * tail - 1) * (2 * d * (1 - tail)).exp()
        # Decimal.copy_abs is exact, including endpoints beyond default precision.
        abs_bound = max(curvature.lo.copy_abs(), curvature.hi.copy_abs())
        peak = max(peak, (upper_integral * I(abs_bound)).hi)
    smaller("finite-interval curvature", I(peak), "13")
    smaller("tail curvature", (d + 1) * (2 * d - 20).exp() * 20, "0.001")


def check():
    bound_reaction_curvature()
    end = I(1) / 14
    # The same convex trapezoidal upper sum as in the round 12 certificate.
    width = (1 - h) / 4
    integral = sum(width * (weight(h + j * width) + weight(h + (j + 1) * width)) / 2
                   for j in range(4))
    k = 2 * (-g - d).exp() * integral
    qmax = (d - 1).exp() / d
    amax = k * (I("2.1") * g).exp()
    smaller("row activity", amax, ".65")
    smaller("row first activity derivative", g * amax, "1.4")
    smaller("row second activity derivative", g * g * amax, "3.1")
    smaller("Q maximum", qmax, "3.1")
    smaller("inverse progress second derivative", (d + 1) * d.exp() * qmax, "381")

    l1 = I(-2).exp() / (4 * 1024) * (qmax * g * amax * end).exp()
    smaller("row L1 parameter Lipschitz constant", l1, ".000046")
    smaller("normalized primitive parameter Lipschitz constant", l1 / 2, ".000023")
    smaller("cutoff first derivative", (I(1) / 3).exp(), "1.4")
    smaller("cutoff second derivative", (I(4) / 3).exp() * max_prime, "3.8")
    smaller("initial row TV", 3 + e_inv * max_prime / 2, "3.2")
    smaller("row TV through T", (I("3.2") + amax * qmax * end)
            * (g * amax * qmax * end / 2).exp(), "4")
    smaller("initial compression for all amplitudes", 768 * I(-3).exp(), "38.25")
    smaller("initial compression up to amplitude 1/4", 192 * I(-3).exp(), "10")
    shoulder = I(16) / 15
    gap = I(".95") * 128 * (-1 - shoulder).exp() * shoulder * shoulder - I(".438")
    greater("shoulder gap at amplitude .95", gap, "17")
    short = I(".01")
    smaller("compression through .01", I("41.25") / (1 - I("41.25") * short) - 3, "71")
    a0, a1, a2, q1, q2 = map(I, [".65", "1.4", "3.1", "3.1", "381"])
    small_l1 = I(".000046")
    forcing = a0 * q2 * a1 * small_l1 / 2
    bshort = (I(".025") + short * forcing) * ((71 + q1 * a1 / 2) * short).exp()
    smaller("first speed derivative through .01", bshort, ".053")
    hrate = q1 * (a1 + a2 * 4) / 2
    hshort = (hrate * short).exp() * short * (
        bshort * bshort + q2 * a1 * a1 * small_l1 * small_l1 / 2
        + q1 * a2 * bshort * small_l1 / 2)
    smaller("second primitive derivative through .01", hshort, ".000036")
    smaller("transverse residual through .01",
            I("3.8") * I(".000023") + I("1.4") * I("1.4") * hshort, ".00016")
    # B(t) <= bscale/(1-13t), and int_0^T(1-13t)^(-2)dt = T/(1-13T).
    bscale = (I(".025") + end * forcing) * (q1 * a1 * end / 2).exp()
    bmax = bscale / (1 - 13 * end)
    hlow = (hrate * end).exp() * (
        bscale * bscale * end / (1 - 13 * end)
        + end * (q2 * a1 * a1 * small_l1 * small_l1 + q1 * a2 * bmax * small_l1) / 2)
    smaller("low-amplitude transverse residual through T",
            I("3.8") * I(".000023") + I("1.4") * I("1.4") * hlow, ".011")

    pulse_l2 = (I(-2).exp() / (128 * 1024) * 10 * 2 * e_inv * max_prime).sqrt()
    smaller("initial channel perturbation L2", pulse_l2, ".00247")
    for cap, bounded_flux, target in [("2.2", False, ".00425"), ("2.21", True, ".0045")]:
        a_cap = k * (I(cap) * g).exp()
        column = g * a_cap * qmax
        row = g * a_cap * (qmax + 13) / 2
        rate = (column * row).sqrt()
        # For the unconditionally extended flux also pay half the planar slope.
        planar_slope = k * (2 * g + d - I(".5")).exp() / (2 * (2 * d).sqrt())
        if bounded_flux:
            rate += planar_slope / 2
        smaller("channel L2 after growth, cap " + cap, pulse_l2 * (rate * end).exp(), target)
    print("Round 20 enclosures: PASS")


if __name__ == "__main__":
    check()
