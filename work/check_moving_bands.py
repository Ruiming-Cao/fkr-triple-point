"""Round 10. Constants for moving speed bands of the fixed double pulse."""

from check_center_curvature import check as check_centres
from check_initial_slopes import I, d, e_inv, g, h, weight
from check_two_compressions import greater, smaller


def check():
    check_centres()
    n = 1024
    t = I('.1')
    c_min = I('.09')/2*(g-I('.60')/14)
    c_max = I('.60')/2*(g+I('.60')/14)
    greater('initial B_w and correction-flow divergence', c_min-I('.002'), '.09')
    smaller('initial B_w and correction-flow divergence', c_max+I('.002'), '.67')
    greater('initial drift B', I('.09')/2-I('.000023'), '.044')
    smaller('initial drift B', I('.60')/2+I('.000023'), '.301')
    greater('initial central-row material velocity-gap growth relative to the gap',
            I('.09')/2*(g-I(13)/14), '.054')

    # v_y(left)-v_y(right) = -integral u_yy. Both endpoints and the
    # connector lie in one bump on its own transverse centre row.
    w = I(16)/15
    radial_slope = 2*w*w*I(-2).exp()/16  # upper bound on |psi_x| / |s|
    odd_curvature = 2*radial_slope
    upper_log = 2*g*radial_slope + I('1.2')/n
    rate_difference = I('.60')*upper_log
    odd_chemical = n*g/2*odd_curvature*rate_difference/(3*64)
    smaller('N^2 times adverse paired u_yy reaction term', odd_chemical, '.012')

    # A point on the connector may see both complete bumps (variation 4/e).
    beta_first = I('.5')*w*w*e_inv
    beta_second = 2*w*w*w*w*e_inv
    scaled_y = 4*e_inv*beta_first/16
    scaled_yy = 4*e_inv*beta_second/16
    uy_sup = 8*I(-2).exp()*beta_first/16
    lambda_y = I('3.2')*g*I('.2')*scaled_y
    lambda_yy = I('3.2')*g*I('.2')*(scaled_yy+g*uy_sup*scaled_y)+lambda_y*lambda_y/n
    chemical_rest = I('.60')/4*(lambda_yy+20*lambda_y*lambda_y/n)
    geometric_loss = I(12)/32*(-1-w).exp()
    smaller('N^2 times remaining adverse row reaction terms', chemical_rest, '.020')
    greater('N^2 times geometric gain', geometric_loss, '.047')
    greater('lower bound for -N^2 G prime at zero', geometric_loss-odd_chemical-chemical_rest, '.015')

    dx = (1-h)/4
    upper_j = sum(dx*(weight(h+i*dx)+weight(h+(i+1)*dx))/2 for i in range(4))
    upper_k = 2*(-g-d).exp()*upper_j
    max_activity = upper_k*(2*g).exp()
    smaller('chemical loss in the transported density',
            max_activity*max_activity*(2*d-1).exp()/(2*d), '7.4')
    greater('mean-area contradiction margin over one',
            (14-I('7.4')*I('1.30')*t)*t/I('1.30')-1, '0')

    area0 = I('1.5')/n
    smaller('planar reaction rate on the initial boxes',
            upper_k*(g*I('1.61')).exp()*(d-1).exp()/d, '.70')
    rate_osc = I('.60')*(g*I(6)/n+I('.70')/(2*n)+I('.002'))
    smaller('initial reaction oscillation on each boundary', rate_osc, '.009')
    possible_flux = I('.020')/4 + I('.030')*I('.050')/2
    smaller('boundary flux cap relative to initial area under the four proposed bounds',
            possible_flux/area0, '4')

    D0_min = (-I(1)/3).exp()/(16*n)
    smaller('initial slope penalty divided by D0', I('.75')/(n*n)/D0_min, '.017')
    greater('normalized terminal width margin', t*(14-I('.017'))-1, '.398')


if __name__ == '__main__':
    check()
