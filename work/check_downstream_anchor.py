"""Enclose the normalized planar depth at progress 0.66 and the two cone budgets."""

from check_initial_slopes import I
from check_two_compressions import greater, smaller


def unnormalized_depth(progress, cells=2048):
    width = progress / cells
    total = I(0)
    q = I(12) / 5
    theta = I(25) / 18
    for j in range(cells):
        l = I((width*j).lo, (width*(j+1)).hi)
        speed = 1 + (1-l).sqrt()
        density = (-theta*(q.sqrt()*speed+q*l)).exp() / (1-l)
        total = total + width*density
    return total


if __name__ == "__main__":
    depth = unnormalized_depth(I(".66")) / unnormalized_depth(I(".5"))
    greater("lower enclosure for normalized depth at 0.66", depth, "1.293")
    smaller("upper enclosure for normalized depth at 0.66", depth, "1.300")
    print(f"normalized depth is in [{depth.lo}, {depth.hi}]")
    t = I(1)/14
    greater("anchor distance from second left boundary", I(".17")-I("2.05")*t, ".0235")
    greater("margin of first planar comparison", I(".25")*I(".497")-I(".25")*I(".25")-I(".66")*t, ".0146")
    greater("initial coefficient in second comparison", I(".01")*I(".027")-I(".01")*I(".01"), ".000169")
    greater("hard ignition margin at velocity -0.37 and progress 0.66",
            I("2.4")*I(".66")-I("2.4").sqrt()*I(".37")-1, ".0107")
