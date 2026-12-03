"""Round 14. Outward bounds for the prescribed heat-smoothed plateau data."""

from check_entropy_shock_tubes import check as check_two_shocks
from check_initial_slopes import I, e_inv, max_prime
from check_two_compressions import greater, smaller


def check():
    check_two_shocks()
    n = 1024
    nu_max = I('1e-12')
    ell = 1 / I('2.4').sqrt()
    # Gaussian one-sided tail beyond 2 sqrt(nu): erfc(1)/2 <= exp(-1)/(2 sqrt(pi)).
    tail = e_inv/(2*I(3).sqrt())
    greater('heat input active behind the transition strip', I('.975')*(1-tail)-ell, '0')
    smaller('heat input below threshold ahead of the strip', I('2.025')*tail-ell, '0')
    greater('Gaussian front derivative dominates the smooth slope in the strip',
            e_inv/(2*nu_max.sqrt())-450, '0')

    left, right = I('.84'), I('.86')
    square = left*left
    min_w = 1/(1-square)
    max_w = 1/(1-right*right)
    min_bump_second = (6*square*square-2)*min_w*min_w*min_w*min_w*(-max_w).exp()
    local_slope = I(n)*e_inv/16*min_bump_second
    # The Gaussian has variance 2 nu. Chebyshev controls the mass outside this window.
    dx = I('.01')/n
    lost = 2*nu_max/(dx*dx)
    peak_lower = (1-lost)*local_slope - 450*lost - 1
    greater('positive slope after initial heat convolution at scaled coordinate .85',
            peak_lower, '50')
    smaller('front atom at distances at least one', 4*nu_max.sqrt(), '1')
    smaller('upper slope on x >= -1/2', I('.438')+450*8*nu_max, '1')

    eta_second = 2*max_prime*(I(4)/3).exp()
    uyy = e_inv*max_prime*eta_second/16
    vy = e_inv*e_inv*eta_second/(16*n)
    smaller('initial absolute transverse curvature', uyy, '.12')
    smaller('initial absolute transverse force', vy, '.000052')
    smaller('initial slope production at any positive global slope maximum',
            -I(50)*50+I('2.4')*50+24+uyy, '-2300')
    smaller('amplitude bootstrap with integrated transverse force .09',
            I('2.025')+I('.09')+I(1)/14, '2.2')
    # The decreasing-in-x slope of the 1D viscous row is compared with a tanh modulus.
    m_init = (I('2.3')*I('2.3')-I('.1')*I('.1'))/8
    m_at_contact = (I('2.3')*I('2.3')-I('2.2')*I('2.2'))/8
    greater('doubled-variable strict forcing margin at viscosity threshold',
            I('.1')*m_at_contact-nu_max, '0')
    greater('initial heat slope fits row drop modulus up to first possible contact',
            m_at_contact-450*nu_max-nu_max.sqrt(), '0')
    alpha = I('.25')
    initial_exponent = alpha*I('.497')-alpha*alpha
    greater('initial localization exponent less integrated reference slope cost, gap',
            initial_exponent-m_init/14, '.0146')


if __name__ == '__main__':
    check()
