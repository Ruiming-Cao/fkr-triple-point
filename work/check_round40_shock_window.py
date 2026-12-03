"""Outward interval checks for the two shock trajectories in round 40."""
from check_initial_slopes import I
from check_two_compressions import greater, smaller


def phase_bounds(t):
    gap = I("101.76").sqrt()
    pos, neg = (I("2.4") + gap)/2, (I("2.4") - gap)/2
    ep, en = (pos*t).exp(), (neg*t).exp()
    return (-neg*ep + pos*en)/gap, (ep-en)/gap


def slope_bound(t):
    beta = I("25.44").sqrt()
    z = (I("448.8") - beta)/(I("448.8") + beta) * (-2*beta*t).exp()
    return I("1.2") + beta*(1+z)/(1-z)


def check():
    t_end = I(1)/14
    a_end, b_end = phase_bounds(t_end)
    smaller("a(T)", a_end, "1.066")
    smaller("b(T)", b_end, ".0796")
    greater("shoulder initial compression", 512*I(-3).exp()-I(".438"), "25.05")
    smaller("negative initial slope bound", 768*I(-3).exp(), "39")
    gap0 = I(2).sqrt()/1024
    for denom, jump in [(25,".000023"), (24,".00043"), (20,".00166"), (16,".00234")]:
        t = I(1)/denom
        a, b = phase_bounds(t)
        err = (39*b-(2-a))*b
        greater("positive error factor", err, "0")
        lower = (I("25.05")*t-1)*gap0/(2*err)*(2*t-b)/b_end
        greater(f"uniform jump starting at 1/{denom}", lower, jump)
    smaller("outer foot radius", b_end*I(".0185"), ".001473")
    smaller("inner foot radius", (a_end+b_end*I(".438"))/(1024*I(2).sqrt()), ".001473")
    greater("separation from the inherited centre gap", I(".00361")-2*I(".001473"), ".00066")
    for denom, cap in [(25,"25.24"), (16,"17.20"), (14,"15.40")]:
        smaller(f"one-sided slope at 1/{denom}", slope_bound(I(1)/denom), cap)


if __name__ == "__main__":
    check()
