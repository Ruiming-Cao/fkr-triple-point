"""Round 7. Enclose the material derivative of the feedback at x=-6/5, y=10."""

from check_initial_slopes import D, I, M, check, d, e_inv, g, h, inside, max_prime


def chemical_factor(progress):
    return (1-progress) * (d*progress).exp()


def check_feedback():
    row = check()[D('1.2')]
    k, u, p = row['k'], row['u'], row['p']
    progress, u_yy = row['progress'], row['u_yy']
    R, F, dm = row['R'], row['F'], row['dm']
    s = I('.6')
    bump_x = (-1/(1-s*s)).exp()
    minus_v_y = bump_x*e_inv/(4*(1+M))
    minus_v_yyy = 6*minus_v_y
    H = R/2 + minus_v_y
    Q = chemical_factor(progress)
    j = d - 1/(1-progress)
    activity = k*(g*u).exp()
    activity_b = k*(g*(1+h)).exp()

    # On [-1.2,-1] the velocity increases, progress decreases, Q increases with
    # progress up to 0.7, and bump(s) decreases from bump(0.6) to zero.
    assert D('.5') < progress.lo <= progress.hi < D('.7')
    activity_segment = I(activity.lo, activity_b.hi)
    Q_segment = I(chemical_factor(I('.5')).lo, Q.hi)
    H_segment = activity_segment*Q_segment/2 + I(0, minus_v_y.hi)
    u_yy_segment = I(0, (max_prime*e_inv/(2*(1+M))).hi)
    width = I('.2')
    # The row from -1 to the lead front is planar at time zero. Its material
    # progress derivative at -1 is -h*a(1+h)*Q, with the front moving at speed 1.
    kappa = Q*(-h*activity_b + (activity_b-activity)/g
               + g*width*activity_segment*H_segment)
    lambda_yy = Q*g*width*activity_segment*u_yy_segment

    D_R = R*(g*H+j*kappa)
    D_Rx = D_R*(g*p-2*j*R) - g*R*dm + kappa*R*R/((1-progress)*(1-progress))
    D_uyy = minus_v_yyy + R*(g*u_yy+j*lambda_yy)/2 - p*u_yy
    D_F = D_uyy - D_Rx/2
    D2_m = D_F - 2*p*dm
    D3_spacing = -D_F - F*p
    print('Feedback growth at x=-1.2, y=10')
    inside('D_t(lambda)', kappa, '-.39', '-.25')
    assert lambda_yy.lo >= 0 and lambda_yy.hi < D('.04')
    inside('D_t(F)', D_F, '.30', '.52')
    inside('D_t^2(m)', D2_m, '.23', '.49')
    inside('L triple prime at time zero', D3_spacing, '-.54', '-.30')


if __name__ == '__main__':
    check_feedback()
