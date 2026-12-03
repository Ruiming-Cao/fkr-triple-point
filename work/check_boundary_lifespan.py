"""Round 11. Initial circulation acceleration and transverse plateau bounds."""

from check_initial_slopes import I, d, e_inv, g, h, weight
from check_moving_bands import check as check_moving_bands
from check_two_compressions import greater, smaller


def bump_derivative_bounds(radius):
    """Absolute derivatives through order three on |s| <= radius."""
    r = I(radius)
    w = 1 / (1 - r*r)
    first = 2*r*w*w
    second = 4*r*r*w*w*w*w + 8*r*r*w*w*w + 2*w*w
    third = (8*r*r*r*w*w*w*w*w*w + 48*r*r*r*w*w*w*w*w
             + 48*r*r*r*w*w*w*w + 12*r*w*w*w*w + 24*r*w*w*w)
    return e_inv*first, e_inv*second, e_inv*third


def check():
    check_moving_bands()
    n = 1024
    area = I(3)/(2*n)
    shear = I('.00021')
    curvature = I('.002')
    qmax = (d-1).exp()/d
    prime, second, third = bump_derivative_bounds('.25')
    up_prime, up_second, _ = bump_derivative_bounds('.375')
    # All integration ends at the planar leading front. Only the two bumps
    # contribute to differences from the unperturbed row.
    vy = e_inv*up_second/(16*n)
    uy_row = 8*I(-2).exp()*up_prime/16
    smaller('physical transverse velocity derivative on the perturbed row', vy, '.001')
    lambda_y = qmax*g*I('.20')*I(4)/n*uy_row
    smaller('physical transverse progress derivative from both bumps', lambda_y, '.001')
    activity_difference = I('.20')*((g*I('.025')).exp()-1)
    material_progress = qmax*(I('.61')*I('.20') + activity_difference/g
                              + g*I('.006')*I('.20')*(I('.601')))
    smaller('initial material derivative of progress, absolute', material_progress, '.42')
    ray_progress = material_progress + shear*shear*I('.60') + 2*shear*lambda_y
    smaller('initial corrected-ray derivative of progress, absolute', ray_progress, '.43')
    rate_osc = I('.60')*(g*I('.301') + 2*I('.43'))
    smaller('oscillation of corrected-ray reaction derivative', rate_osc, '.91')

    uy = prime*prime/16
    uyy = prime*second/16
    uxy = I(n)*second*prime/16
    uxx = I('.438')*I('.438')*(4+g+2*d*h) + I(n)*n*third*e_inv/16
    slope_w = (uxy + shear*uxx)/(14*14)
    slope_tv = slope_w*I(12)/n + curvature/2
    smaller('total variation of the inverse slope around the initial rectangle', slope_tv, '.010')
    vyy_inverse = (e_inv*third/(16*n) + 2*shear*uyy
                   + shear*shear*uxy + uy*curvature)
    drift_y = I('.60')*(lambda_y + I('.60')*shear)/2 + vyy_inverse
    smaller('initial fixed-speed transverse drift derivative, absolute', drift_y, '1')
    acceleration = (I('.91')/8 + I(12)/(14*n) + I('.901')*I('.010'))
    smaller('absolute initial area acceleration divided by initial area', acceleration/area, '90')
    t = I('.1')
    weighted_flux = I('.67')*t*t/2 + 150*t*t*t/6
    smaller('weighted flux budget if normalized acceleration stays at most 150',
            weighted_flux, '.03')

    width = (1-h)/4
    upper_j = sum(width*(weight(h+i*width)+weight(h+(i+1)*width))/2 for i in range(4))
    k_upper = 2*(-g-d).exp()*upper_j
    rate_at_three = k_upper*(3*g).exp()*qmax
    smaller('plateau maximum speed in the continuation bootstrap',
            I('2.025')+rate_at_three/32, '2.5')
    greater('cutoff margin for the lower speed bootstrap', I('.975')-1/I('2.4').sqrt(), '0')
    smaller('largest central material speed in the comparison', I('1.61')+I('.72')/16, '1.66')
    centre_compression = I(n)/8*I(-2).exp()-I('.438')
    greater('initial central plateau compression', centre_compression, '16')
    smaller('upper bound for classical lifespan from a central ray', 1/centre_compression, '.060')
    smaller('material speed on the finite interval of reference labels', 1+h+I('.025')+I('.72')/16, '2')
    smaller('upper slope-production bound when compression is between zero and one',
            1 + g*I('1.44')/2 + d*I('1.44')*I('1.44')/2, '7')
    greater('distance of pulse labels from the inner comparison boundary',
            -I('1.503')-(-I('1.77')+I(4)/16), '0')
    threshold = I(6)*(I('.03')-I('.67')*t*t/2)/(t*t*t)
    assert threshold.lo == threshold.hi == I('159.9').lo
    print('necessary normalized peak acceleration threshold: 159.9')
    smaller('logarithmic growth rate of a regular plateau speed band',
            I('1.44')/2*(g+d*I('1.44')/14), '1.8')


if __name__ == '__main__':
    check()
