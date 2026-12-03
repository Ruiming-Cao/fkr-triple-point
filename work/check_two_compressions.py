"""Round 8. Outward enclosures for the two offset compact perturbations."""

from check_initial_slopes import D, I, d, e_inv, g, h, weight


def greater(name, bound, threshold):
    assert bound.lo > D(threshold), (name, bound.lo, threshold)
    print(f'{name} > {threshold}')


def smaller(name, bound, threshold):
    assert bound.hi < D(threshold), (name, bound.hi, threshold)
    print(f'{name} < {threshold}')


def check():
    n = 1024
    # Jensen and trapezoids for the original ZND integral J.
    width = (1-h)/4
    lower_j = sum(width*weight(h+(i+I('.5'))*width) for i in range(4))
    upper_j = sum(width*(weight(h+i*width)+weight(h+(i+1)*width))/2 for i in range(4))
    J = I(lower_j.lo, upper_j.hi)
    k = 2*(-g-d).exp()*J
    greater('k', k, '.005')
    smaller('k', k, '.006')
    minimum_at = (g+(g*g+8*d).sqrt())/(4*d)
    smaller('background slope upper bound', J/weight(minimum_at), '.438')
    low_z = I('.25')
    greater('integral from 1/4 to h minus J, lower bound',
            (h-low_z)*weight((h+low_z)/2)-J, '0')
    slope_floor = I('.62')/I('2.9')
    greater('background slope margin over .62/2.9 on [-2,-1]',
            J/I(max(weight(low_z).hi, weight(h).hi))-slope_floor, '0')

    amplitude = I(-3).exp()/2
    smaller('perturbation velocity magnitude bound', amplitude, '.025')
    Qmax = (d-1).exp()/d
    progress_error = I(4)/n*Qmax*k*(2*g).exp()*((g*amplitude).exp()-1)
    smaller('progress error bound', progress_error, '.001')
    progress_max = 1-low_z*low_z+progress_error
    smaller('maximum progress on [-2,-1]', progress_max, '.94')

    # Both boxes have |s|, |eta| <= 1/4; w=(1-s^2)^(-1) <= 16/15.
    wmax = I(16)/15
    bump_min = (-wmax).exp()
    curvature_min = (2-I(6)/256)*bump_min
    compression = I(n)/16*curvature_min*bump_min - I('.438')
    greater('compression on both boxes', compression, '14')
    greater('compression at each box centre', (I(n)/8)*I(-2).exp()-I('.438'), '16')
    prime_max = I('.5')*wmax*wmax*e_inv
    second_max = 2*wmax*wmax*wmax*wmax*e_inv
    transverse = prime_max*second_max/16
    smaller('absolute transverse curvature on both boxes', transverse, '.02')

    # Q=(1-lambda) exp(d lambda) is single-peaked, so its minimum is at an endpoint.
    Q_min = I(min((I('.5')*(d*I('.5')).exp()).lo,
                  (I('.06')*(d*I('.94')).exp()).lo))
    R_min = k*(g*(1+low_z-amplitude)).exp()*Q_min
    greater('reaction lower bound', R_min, '.09')
    u_max = 1+h+amplitude
    smaller('upper bound on -jR when j is negative', k*(g*u_max+d*I('.94')).exp(), '6')
    feedback_ratio = -I('.02')/14 + I('.09')/2*(g-I(6)/14)
    greater('feedback divided by compression, lower bound', feedback_ratio, '.07')

    # Outward shoulders face each other in velocity; the inner shoulders separate.
    shoulder_gap = I(9)/(2*n)
    closing_speed = I(4)/5*bump_min*bump_min/16 - I('.438')*shoulder_gap
    greater('longitudinal closing speed on the two outer shoulders minus 1/300',
            closing_speed-I(1)/300, '0')

    # The whole connector between these shoulders lies at depths 1.497 to 1.503.
    z_lower = h-I('.438')*I('.503')
    z_upper = h-slope_floor*I('.497')
    greater('progress lower bound on the shoulder connector', 1-z_upper*z_upper-progress_error, '.63')
    smaller('progress upper bound on the shoulder connector', 1-z_lower*z_lower+progress_error, '.765')
    smaller('reaction on the shoulder connector', k*(g*(1+z_upper+amplitude)).exp()*Qmax, '.60')
    smaller('upper log slope of Q', d-1/I('.37'), '1')
    greater('lower log slope of Q', d-1/I('.235'), '-1')
    log_gain = g/300 - I('.60')*shoulder_gap
    transverse_force_difference = 2*e_inv*second_max/(16*n)
    greater('initial relative material acceleration lower bound',
            I('.09')*log_gain/2-transverse_force_difference, '.0001')
    smaller('uniform chemical factor for the time budget when u <= 2', k*(2*g+d).exp(), '13')


if __name__ == '__main__':
    check()
