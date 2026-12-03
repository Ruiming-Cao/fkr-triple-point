"""Round 12. Outward enclosures for two shocks on the transverse plateau."""

from check_boundary_lifespan import check as check_plateau
from check_initial_slopes import I, d, e_inv, g, h, max_prime, weight
from check_two_compressions import greater, smaller


def check():
    check_plateau()
    n = 1024
    t = I(1)/14
    tau = I(1)/16
    width = (1-h)/4
    upper_j = sum(width*(weight(h+i*width)+weight(h+(i+1)*width))/2 for i in range(4))
    k = 2*(-g-d).exp()*upper_j
    qmax = (d-1).exp()/d
    rate = k*(g*I('2.2')).exp()*qmax
    smaller('rate up to speed 2.2', rate, '2')
    smaller('upper bootstrap of the speed', I('2.025')+t, '2.1')
    smaller('log chemical factor spatial Lipschitz bound, negative branch',
            k*(g*I('2.2')+d).exp(), '20')
    smaller('log chemical factor spatial Lipschitz bound, positive branch', d*rate, '20')
    smaller('frozen force Lipschitz in velocity', g*rate/2, '2.4')
    smaller('frozen force Lipschitz in position', 20*rate/2, '24')
    greater('log force order after raw trajectories cross', g-20*t, '0')
    smaller('plateau perturbation amplitude', max_prime*e_inv/16, '.0185')
    w = I(16)/15
    gap_ratio = I(n)/8*(-1-w).exp()*w*w - I('.438')
    greater('initial shoulder velocity gap divided by separation', gap_ratio, '18')
    greater('relative reversed separation at time 1/16', 18*tau-1, '.0625')
    fourth_power = 4*e_inv
    k0 = I('.438')+I(n)*e_inv/16*4*fourth_power*fourth_power*fourth_power*fourth_power
    smaller('two-sided Lipschitz constant of the smooth extended initial data', k0, '450')

    # A and B solve y''=24*y+2.4*y', with initial data (1,0) and (0,1).
    gap = (I('2.4')*I('2.4')+4*24).sqrt()
    rp, rm = (I('2.4')+gap)/2, (I('2.4')-gap)/2
    ep, em = (rp*t).exp(), (rm*t).exp()
    a = (-rm*ep+rp*em)/gap
    b = (ep-em)/gap
    smaller('phase displacement majorant A(T)', a, '1.07')
    smaller('phase displacement majorant B(T)', b, '.081')
    # B(t)-t and A(t)-1 increase to their values at T.
    radius = (I('1.07')+I('.081')*I('.438'))/(4*n)+I('.081')*I('.0185')
    smaller('physical radius of the two shoulder images around their centre', radius, '.00178')
    centre_gap = I(4)/n*(1-I('.07')-(I('.081')-t)*I('.438'))
    greater('separation between the two raw centre trajectories', centre_gap, '.00361')
    greater('lower bound on separation of the two shocks', centre_gap-2*I('.00178'), '.00005')
    flow = (I('7.5')*t).exp()
    smaller('conversion of a forward image jump to shoulder position error',
            455*flow*flow/25, '54')
    jump_at_tau = I(1)/(2*n*16*108)
    lasting_jump = 5*(-I('7.5')*(t+tau)).exp()*jump_at_tau/455
    greater('one surviving shoulder jump per pulse at 1/16', jump_at_tau, '.00000028')
    greater('jump on each curve throughout the common interval', lasting_jump, '.000000001')


if __name__ == '__main__':
    check()
