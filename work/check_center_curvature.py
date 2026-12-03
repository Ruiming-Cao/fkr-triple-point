"""Round 9. Enclose the true row-reaction terms at both compression centres."""

from check_initial_slopes import I, d, e_inv, g, h, weight
from check_two_compressions import check as check_initial_boxes, greater, smaller


def check():
    check_initial_boxes()
    n = 1024
    # The integral starting at a centre sees at most one half bump and one
    # full bump. Bounds on the integrals in this block are multiplied by n.
    w = I(16)/15
    transverse_first = I('.5')*w*w*e_inv
    transverse_second = 2*w*w*w*w*e_inv
    scaled_variation = 3*e_inv
    scaled_y = scaled_variation*transverse_first/16
    scaled_yy = scaled_variation*transverse_second/16
    y_sup = 8*I(-2).exp()*transverse_first/16
    smaller('N times integral of |u_y|', scaled_y, '.015')
    smaller('N times integral of |u_yy|', scaled_yy, '.067')
    smaller('sup |u_y| on the row perturbation', y_sup, '.015')

    # On the entire support, z <= h-(.62/2.9)*.497 and |psi_x| < .025.
    width = (1-h)/4
    upper_j = sum(width*(weight(h+i*width)+weight(h+(i+1)*width))/2 for i in range(4))
    upper_k = 2*(-g-d).exp()*upper_j
    peak_u = 1+h-(I('.62')/I('2.9'))*I('.497')+I('.025')
    smaller('activity on the pulse supports', upper_k*(g*peak_u).exp(), '.20')
    smaller('chemical factor Q at any progress', (d-1).exp()/d, '3.2')
    i_y = g*I('.20')*scaled_y
    i_yy = g*I('.20')*(scaled_yy+g*y_sup*scaled_y)
    lambda_y = I('3.2')*i_y
    lambda_yy = I('3.2')*i_yy + lambda_y*lambda_y/n
    smaller('N times |lambda_y|', lambda_y, '.021')
    smaller('N times |lambda_yy|', lambda_yy, '.097')
    inv_deficit = 1/(1-I('.765'))
    half_R_yy = I('.60')/2*(lambda_yy+(1+inv_deficit*inv_deficit)*lambda_y*lambda_y/n)
    smaller('N times |R_yy|/2', half_R_yy, '.030')

    geometric = 12*I(-2).exp()/16
    greater('N times initial material derivative of u_yy', geometric-half_R_yy, '.070')
    smaller('N times initial material derivative of u_yy', geometric+half_R_yy, '.132')
    smaller('initial centre velocity', peak_u-I('.025'), '1.61')
    greater('initial centre velocity', 1+h-I('.438')*I('.503'), '1.48')
    smaller('reaction for velocities at most 2', upper_k*(2*g).exp()*(d-1).exp()/d, '1.44')
    greater('lower velocity after a transverse integral of .80, minus ignition threshold',
            I('1.48')-I('.80')-1/I('2.4').sqrt(), '0')

    # Initial inverse graph on |s|, |y-b_i| <= 1/4.
    uy = transverse_first*transverse_first/16
    shear = uy/14
    uxy = I(n)/16*transverse_second*transverse_first
    beta_third = e_inv*(24*I('.25')*I('.25')*I('.25')*w*w*w*w
                        +2*(2*w*w*w*w*w+I('.5')*w*w*w*w*w*w))
    base_xx = I('.438')*I('.438')*(4+g+2*d*h)
    uxx = base_xx + I(n)*n/16*beta_third*e_inv
    inverse_curve = (transverse_second*transverse_first/16+2*uxy*shear+uxx*shear*shear)/14
    smaller('absolute initial inverse slope on both boxes', shear, '.00021')
    smaller('absolute initial inverse curvature on both boxes', inverse_curve, '.002')
    smaller('absolute initial V_y at fixed velocity on both boxes',
            e_inv*transverse_second/(16*n)+uy*shear, '.000023')

    # Pair the two halves of the right bump as seen from the left centre.
    lower_j = sum(width*weight(h+(i+I('.5'))*width) for i in range(4))
    max_f = I(max(weight(I('.54')).hi, weight(h).hi))
    greater('positive margin forcing planar z below .54 at the centres',
            I('.497')*lower_j-(h-I('.54'))*max_f, '0')
    greater('centre progress above .7', 1-I('.54')*I('.54')-I('.001'), '.7')
    greater('unperturbed activity near the centres', I('.005')*(g*I('1.48')).exp(), '.07')
    smaller('background activity derivative near the centres', g*I('.438')*I('.20'), '.189')
    greater('coefficient of longitudinal right pulse at the left row', (-w).exp()/16, '.021')
    greater('positive paired integral lower bound',
            I('.14')*g*I('.021')*I(-2).exp()-I('.378')*e_inv/n, '0')


if __name__ == '__main__':
    check()
