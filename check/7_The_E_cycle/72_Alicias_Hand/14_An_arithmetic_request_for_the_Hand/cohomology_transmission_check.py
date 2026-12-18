"""Finite exact controls of the cohomology/real-energy bridge.
Default: enumerate finite involutions. For zeta, check rectangular windows or circular contours with Arb.
"""
from itertools import product
from pathlib import Path
from fractions import Fraction
from math import ceil, floor, isqrt
import json

class ContourUnresolved(ArithmeticError):
    """The available subdivisions did not enclose a unique integer count or requested moments."""

# Historical Arb precision for rectangular receipts predating the precision field.
_RECTANGLE_PRECISION = 112
_WINDOW_PIECES = (256, 1024, 4096, 16384, 65536)
_MOMENT_PIECES = (*_WINDOW_PIECES, 262144)

def _thousandths(value):
    scaled = 1000 * value
    return [int(scaled.lower().floor().unique_fmpz()),
            int(scaled.upper().ceil().unique_fmpz())]

def involutions(points):
    if not points:
        yield {}
        return
    i,*rest=points
    for tail in involutions(rest):
        yield {i:i,**tail}
    for j in rest:
        for tail in involutions([k for k in rest if k!=j]):
            yield {i:j,j:i,**tail}

def main():
    totals=dict(involutions=0,stable_extensions=0,maximal_increments=0,negative_extensions=0)
    counterexample=None
    for n in range(7):
        for sigma in involutions(list(range(n))):
            totals['involutions']+=1
            orbits=[{i,sigma[i]} for i in range(n) if i<=sigma[i]]
            # An orbit is outside F', new, or already in F.
            for labels in product(range(3),repeat=len(orbits)):
                F=set().union(*(o for o,k in zip(orbits,labels) if k==2))
                Fp=set().union(*(o for o,k in zip(orbits,labels) if k>=1))
                E=Fp-F
                dim=lambda X: sum(sigma[i]==i for i in X)
                increment=dim(Fp)-dim(F)
                pairs=sum(i<sigma[i] for i in E)
                assert increment+2*pairs==len(E)
                assert (increment==len(E))==(pairs==0)
                totals['stable_extensions']+=1
                if pairs==0:
                    totals['maximal_increments']+=1
                    # Identity realization preserves each interaction on this block.
                    assert all(sigma[i]==i for i in E)
                else:
                    totals['negative_extensions']+=1
                    i=next(i for i in E if i<sigma[i]); j=sigma[i]
                    v={i:1,j:-1}
                    q=sum(v.get(k,0)*v.get(sigma[k],0) for k in E)
                    assert q==-2
                    # All old fixed-point classes survive, yet the new block is negative.
                    if F and dim(F)>0 and counterexample is None:
                        counterexample=dict(sigma=sigma,old=sorted(F),new=sorted(E),
                                            old_dim=dim(F),total_dim=dim(Fp),energy=q)
    result=dict(scope='abstract finite mirrors, sizes 0 through 6',totals=totals,
                preserved_old_classes_but_negative_new_block=counterexample)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(totals))

def _prime_zeta_evaluator(cutoff, order, factor_bound, loss_exponent):
    """Enclose zeta and its derivative by Euler--Maclaurin on a contour.

    On the surrounding disks of radius 1/4, require Re(s) >= 1-loss_exponent
    and |s+j| <= factor_bound for 0 <= j < 2*order. Cauchy's estimate then
    bounds the derivative of the remainder by four times its supremum.
    """
    from math import factorial
    from flint import acb, arb

    half = arb(1) / 2
    if loss_exponent >= 2*order:
        raise ValueError("Euler--Maclaurin remainder requires Re(s) > 1 - 2*order.")
    exponent = arb(loss_exponent.numerator) / loss_exponent.denominator
    loss = (4 * (factor_bound / (2*arb.pi()*cutoff))**(2*order)
            * arb(cutoff)**exponent / (2*order-exponent))
    logs = [arb(0)] * (cutoff + 1)
    for n in range(2, cutoff + 1):
        factor = next((k for k in range(2, n) if n % k == 0), n)
        logs[n] = arb(n).log() if factor == n else logs[factor] + logs[n // factor]
    coefficients = [arb.bernoulli(2*r) / factorial(2*r) / cutoff**(2*r-1)
                    for r in range(1, order+1)]

    ball = arb(0, loss)
    uncertainty = acb(ball, ball)

    def values(s):
        powers = [(-s*log_n).exp() for log_n in logs[1:]]
        series = sum(powers[:-1], acb(0))
        derivative = -sum((v*log_n for v, log_n in zip(powers[:-1], logs[1:-1])), acb(0))
        tail = cutoff/(s-1) + half
        tail_derivative = -cutoff/(s-1)**2
        rising, slope = acb(1), acb(0)
        for j in range(2*order-1):
            slope, rising = slope*(s+j)+rising, rising*(s+j)
            if j % 2 == 0:
                coefficient = coefficients[j//2]
                tail += coefficient*rising
                tail_derivative += coefficient*slope
        return (series+powers[-1]*tail+uncertainty,
                derivative+powers[-1]*(tail_derivative-logs[-1]*tail)+4*uncertainty)
    return values


def _newton_root_receipt(moments, count):
    """Enclose the monic root polynomial, retaining multiplicity, then test real brackets."""
    from flint import arb
    coefficients = [arb(1)]  # descending powers, Newton's identities
    for k in range(1, count+1):
        total = sum((coefficients[k-j]*moments[j].real for j in range(1, k+1)), arb(0))
        coefficients.append(-total/k)
    brackets = []
    previous = None
    # A strict change across a pair of rational samples witnesses one real root.
    # Undecided samples are skipped; all bracket endpoints are strictly signed.
    divisions = max(32, 8*count)
    for j in range(divisions+1):
        sample = Fraction(2*j-divisions, divisions)
        x = arb(sample.numerator)/sample.denominator
        value = coefficients[0]
        for coefficient in coefficients[1:]:
            value = value*x + coefficient
        sign = 1 if value > 0 else -1 if value < 0 else 0
        if sign:
            if previous is not None and previous[1] != sign:
                brackets.append([str(previous[0]), str(sample)])
            previous = sample, sign
    return dict(coefficients_1000=[_thousandths(x) for x in coefficients],
                real_brackets=brackets, status=(
                    "all_real_simple" if len(brackets) == count else "inconclusive"))


def _check_zeta_window(low, high, minimum_pieces=256, *, require_positive=True, count_only=False,
                       moment_scale=None, cutoff=32, second_edge_groups=None, precision_bits=_RECTANGLE_PRECISION, block_size=None, reconstruct=False):
    """Enclose counts or moments on a stable height window.

    Ordinate w = (s - 1/2)/i - (low+high)/2, with |Im w| <= 1.
    All integration bounds include the whole segment, rounded outwards.
    """
    from flint import acb, arb, ctx

    with ctx.workprec(precision_bits):
        if not (1 <= low < high):
            raise ValueError("Expected increasing rational heights at or above one.")
        order = 8
        def rational_ball(x):
            return arb(x.numerator) / x.denominator

        center = rational_ball(low + high) / 2
        radius = rational_ball(high - low) / 2
        window = [int(x) if x.denominator == 1 else str(x) for x in (low, high)]
        half = arb(1) / 2
        pi = arb.pi()
        # On every surrounding disk of radius 1/4, Re(s) >= -3/4
        # and (4 |s+j|)^2 <= 67^2 + (4 high + 1)^2 for 0 <= j <= 15.
        # Retain the original bound 30 for the first cell.
        # Cauchy's estimate on the disk gives |R'| <= 4 |R|_sup.
        factor_bound = max(30, isqrt(67**2 + (4*ceil(high)+1)**2)//4 + 1)
        values = _prime_zeta_evaluator(cutoff, order, factor_bound, Fraction(7, 4))

        imaginary_unit = acb(0, 1)
        corners = [acb(-radius,-1), acb(radius,-1), acb(radius,1), acb(-radius,1), acb(-radius,-1)]

        # Edge order in the rotated coordinate: right, top, left, bottom.
        # Lower densities are for 2π Re(moment), in increasing physical coordinate.
        if second_edge_groups is not None and (count_only or second_edge_groups <= 0):
            raise ValueError("Positive group count and second moment required.")
        edge_scale = 1024 if moment_scale is None else moment_scale
        edge_lower = {}
        def contour_moments(pieces):
            terms = 2*block_size-1 if block_size is not None else (1 if count_only else 3)
            if reconstruct:
                terms = block_size+1
            sums = [acb(0) for _ in range(terms)]
            edge_lower.clear()
            for edge, start, end in zip(("right","top","left","bottom"), corners, corners[1:]):
                if second_edge_groups:
                    if pieces % second_edge_groups:
                        raise ValueError("The edge mesh must divide into equal groups.")
                    minima = [None] * second_edge_groups
                    edge_lower[edge] = minima
                step = (end-start)/pieces
                for j in range(pieces):
                    w = start+step*(j+arb(half,half))
                    zeta, dzeta = values(half+imaginary_unit*(center+w))
                    if zeta.contains(0):
                        return None
                    # ds = i dw, so the i in ds cancels that in 1/(2 pi i).
                    weight = step*dzeta/(2*pi*zeta)
                    if second_edge_groups:
                        f = w**2 * dzeta / zeta
                        oriented = {"right": f.real, "top": -f.imag, "left": -f.real, "bottom": f.imag}[edge]
                        index = j if edge in ("right","bottom") else pieces - 1 - j
                        group = index // (pieces // second_edge_groups)
                        bound = floor(Fraction(str((edge_scale * oriented).lower().fmpq())))
                        previous = minima[group]
                        minima[group] = bound if previous is None else min(bound, previous)
                    sums[0] += weight
                    for k in range(1, len(sums)):
                        sums[k] += weight*((w/radius if block_size is not None else w)**k)
            return sums

        subdivisions = _WINDOW_PIECES if moment_scale is None else _MOMENT_PIECES
        for pieces in (n for n in subdivisions if n >= minimum_pieces):
            sums = contour_moments(pieces)
            if sums is None:
                continue
            count = sums[0].real.unique_fmpz()
            if count is None:
                continue
            # Mirror stability in w makes all three exact moments real.
            if not all(s.imag.contains(0) for s in sums):
                raise ArithmeticError("A moment enclosure excludes the real axis.")
            if block_size is not None:
                if count != block_size:
                    raise ValueError(f"Expected {block_size} occurrences, counted {count}.")
                if reconstruct:
                    receipt = _newton_root_receipt(sums, block_size)
                    if receipt['status'] == 'all_real_simple' or pieces == subdivisions[-1]:
                        return dict(height_window=window, zero_count=int(count), pieces_per_edge=pieces,
                                    prime_log_cutoff=cutoff, **receipt)
                    continue
                # Real symmetric Hankel matrix of normalised ordinate moments.
                # Strict positivity suffices. Multiple roots may yield a singular form.
                matrix = [[sums[i+j].real for j in range(block_size)] for i in range(block_size)]
                matrix[0][0] = arb(block_size)
                pivots = []
                for k in range(block_size):
                    pivot = matrix[k][k]
                    pivots.append(_thousandths(pivot))
                    if not pivot > 0:
                        break
                    for i in range(k+1, block_size):
                        for j in range(i, block_size):
                            entry = matrix[i][j] - matrix[i][k]*matrix[j][k]/pivot
                            matrix[i][j] = matrix[j][i] = entry
                else:
                    return dict(height_window=window, zero_count=int(count), pieces_per_edge=pieces,
                                prime_log_cutoff=cutoff, pivot_enclosures_1000=pivots,
                                status="positive_definite")
                if pivot < 0 or pieces == subdivisions[-1]:
                    return dict(height_window=window, zero_count=int(count), pieces_per_edge=pieces,
                                prime_log_cutoff=cutoff, pivot_enclosures_1000=pivots,
                                status="negative_pivot" if pivot < 0 else "inconclusive")
                continue
            if count_only:
                return dict(height_window=window, zero_count=int(count),
                            pieces_per_edge=pieces, prime_log_cutoff=cutoff,
                            denominator=1000, count_interval=_thousandths(sums[0].real))
            if count != 2:
                raise ArithmeticError(f"The window contains {count} zero indices; two were requested.")
            discriminant = 2*sums[2].real - sums[1].real**2
            if not require_positive or discriminant > 0:
                record = dict(height_window=window, zero_count=2,
                            pieces_per_edge=pieces, prime_log_cutoff=cutoff,
                            denominator=1000, count_interval=_thousandths(sums[0].real),
                            first_centered=_thousandths(sums[1].real),
                            second_centered=_thousandths(sums[2].real),
                            discriminant=_thousandths(discriminant))
                if moment_scale is not None:
                    def outward(x):
                        lo = Fraction(str(x.lower().fmpq()))
                        hi = Fraction(str(x.upper().fmpq()))
                        return [floor(lo*moment_scale), ceil(hi*moment_scale)]
                    # A mirror-stable pair has real sum and discriminant.
                    # Retain the raw imaginary enclosures to check this intersection.
                    delta = 2*sums[2] - sums[1]**2
                    if not delta.imag.contains(0):
                        raise ArithmeticError("The discriminant enclosure excludes the real axis.")
                    record['mirror_stable'] = True
                    record['moment_box'] = dict(scale=moment_scale, sum_re=outward(sums[1].real),
                                                 sum_im=outward(sums[1].imag), delta_re=outward(delta.real),
                                                 delta_im=outward(delta.imag))
                if second_edge_groups:
                    record["second_edge_lower"] = dict(scale=edge_scale, groups=second_edge_groups, edges=edge_lower)
                    record["precision_bits"] = precision_bits
                    record["em_order"] = 2*order
                return record
        raise ContourUnresolved(f"The enclosures did not certify the request on [{low}, {high}].")



def reflected_left_103(receipt):
    """Compare a reflected prime/gamma enclosure with each original signed left-edge floor."""
    from flint import acb, arb, ctx

    table = receipt["second_edge_lower"]
    groups, scale = table["groups"], table["scale"]
    if (receipt["height_window"] != [99, 105] or table["scale"] != 1024 or
            table["groups"] != 256 or len(table["edges"]["left"]) != 256 or len(table["edges"]["right"]) != 256):
        raise ValueError("Expected the [99,105] left-edge mesh and positive subdivision count.")
    pieces_per_group, remainder = divmod(receipt["pieces_per_edge"], groups)
    if remainder or pieces_per_group < 1:
        raise ValueError("The received subdivision must split exactly into its groups.")
    low, high = receipt["height_window"]
    center = Fraction(low + high, 2)
    gamma_remainder = Fraction(3 * 2**2, low**2)
    bits = receipt.get("precision_bits", _RECTANGLE_PRECISION)
    with ctx.workprec(bits):
        logpi = arb.pi().log()
        # Both digamma arguments have real part 3/4 and |Im| >= 99/2.
        # StirlingVert.digamma_stirling bounds the complex error on each by 12/99².
        component_error = arb(0, arb(gamma_remainder.numerator)/gamma_remainder.denominator)
        gamma_error = acb(component_error, component_error)
        gamma_floors = []
        half = arb(1)/2
        for k in range(groups):
            bounds = []
            for j in range(pieces_per_group):
                t = low + (high-low)*(pieces_per_group*k + j + arb(half,half))/(groups*pieces_per_group)
                s = acb(-half,t)
                r = 1-s
                a, b = (s+2)/2, r/2
                correction = (a.log()-1/(2*a) + b.log()-1/(2*b))/2 + gamma_error - logpi - 1/s
                density = (acb(t-arb(center.numerator)/center.denominator,1)**2 * correction).real
                bounds.append(int((scale*density).lower().floor().unique_fmpz()))
            gamma_floors.append(min(bounds))
        floors = [a+b for a,b in zip(table["edges"]["right"], gamma_floors)]
        margins = [a-b for a,b in zip(floors,table["edges"]["left"])]
        return dict(height_window=[low,high], precision_bits=bits,
                    precision_source="received" if "precision_bits" in receipt else "historical default", edge="left", scale=scale, groups=groups,
                    pieces_per_group=pieces_per_group, gamma_remainder=str(gamma_remainder), gamma_floors=gamma_floors, reflected_floors=floors,
                    passed=sum(m>=0 for m in margins), minimum_margin=min(margins),
                    worst_group=margins.index(min(margins)))



def right171_prime_sum(receipt):
    """Lower-bound the oriented right density by truncating the log-derivative series."""
    from flint import arb, acb, ctx
    table = receipt["second_edge_lower"]
    groups, scale = table["groups"], table["scale"]
    if receipt["height_window"] != [99,105] or groups != 256 or scale != 1024:
        raise ValueError("Expected the rectangle and mesh of the Lean tile-171 theorem.")
    K = receipt["prime_log_cutoff"]
    if K < 2:
        raise ValueError("The decreasing integral bound requires a cutoff of at least two.")
    with ctx.workprec(receipt["precision_bits"]):
        # Total absolute mass is -ζ'(3/2)/ζ(3/2). Bound both real tails by integrals.
        nums = [1/(arb(n)*arb(n).sqrt()) for n in range(1,K+1)]
        mass = (sum(arb(n).log()*v for n,v in enumerate(nums,1))
                +(2*arb(K).log()+4)/arb(K).sqrt())/(sum(nums)+2/arb(K+1).sqrt())
        trials = []
        for cutoff in (256,1024,4096,16384):
            prime = bytearray([1])*(cutoff+1)
            terms = []
            for p in range(2,cutoff+1):
                if prime[p]:
                    prime[2*p::p] = bytes(cutoff//p-1)
                    n, exponent = p, 1
                    logp = arb(p).log()
                    while n <= cutoff:
                        terms.append((exponent*logp,logp/(arb(n)*arb(n).sqrt())))
                        n *= p
                        exponent += 1
            tail = mass - sum(b for _,b in terms)
            floors = []
            for j in range(16):
                t = 99+6*(171+(j+arb(arb(1)/2,arb(1)/2))/16)/groups
                w = acb(t-102,-1)
                q = sum((-b*acb(0,-t*h).exp() for h,b in terms),acb(0))
                bound = (w*w*q).real-abs(w*w)*tail
                floors.append(int((scale*bound).lower().floor().unique_fmpz()))
            right = min(floors)
            # gamma_lower_103_104 gives -1/16 throughout this tile.
            left = right-scale//16
            target = table["edges"]["left"][171]
            trials.append(dict(cutoff=cutoff,terms=len(terms),right=right,left=left))
            if left >= target:
                break
        return dict(tile=171,scale=scale,precision_bits=ctx.prec,subdivisions=16,
                    real_mass_cutoff=K, trials=trials,target=target,passed=left>=target)


def check_zeta_disk(real, height, radius, *, contacts=(), pivot=False):
    """Count zeros with multiplicity by integrating on the actual circle."""
    from flint import acb, arb, ctx

    real, height, radius = map(Fraction, (real, height, radius))
    if radius <= 0 or abs(height) - radius < 1:
        raise ValueError("Expected a positive radius and a disk in |Im(s)| >= 1.")
    if contacts and (len(contacts) != 2 or contacts[0] == contacts[1]):
        raise ValueError("Expected two distinct trial contacts.")
    cutoff, order = 32, 8
    # Enclose all points of every Cauchy disk used for the remainder.
    pad = radius + Fraction(1, 4)
    min_real = real - pad
    if 1 - min_real >= 2*order:
        raise ContourUnresolved("This circle exceeds the available Euler--Maclaurin remainder bound.")
    max_shift = max(abs(min_real), abs(real + pad + 2*order - 1))
    squared_bound = max_shift**2 + (abs(height) + pad)**2
    factor_bound = isqrt(ceil(squared_bound)) + 1
    with ctx.workprec(112):
        def ball(q):
            return arb(q.numerator) / q.denominator

        values = _prime_zeta_evaluator(cutoff, order, factor_bound, 1 - min_real)
        centre = acb(ball(real), ball(height))
        radial = ball(radius)
        half = arb(1) / 2
        unit_interval = arb(half, half)
        contact_centres = [acb(half, ball(t)) for t in contacts]
        for pieces in (256, 1024, 4096, 16384, 65536):
            reflected_square = acb(0)
            pressure = [acb(0) for _ in contacts]
            integral = acb(0)
            for j in range(pieces):
                # u goes counterclockwise through one turn. After division by
                # 2*pi*i the differential is radius * exp(2*pi*i*u) du.
                direction = (2*acb((j + unit_interval)/pieces)).exp_pi_i()
                zeta, derivative = values(centre + radial*direction)
                if zeta.contains(0):
                    break
                mass = radial * direction * derivative / (pieces * zeta)
                integral += mass
                if pivot:
                    offset = radial * direction + 2*(centre.real-half)
                    reflected_square -= offset**2 * mass
                for k, contact in enumerate(contact_centres):
                    # Width one: -(exp(-((s-1/2)/i-t)^2)) times contour mass.
                    pressure[k] -= ((centre + radial*direction - contact)**2).exp() * mass
            else:
                count = integral.real.unique_fmpz()
                if count is None:
                    continue
                if count < 0 or not integral.imag.contains(0):
                    raise ArithmeticError("Invalid enclosure of the disk count.")
                stable = real == Fraction(1, 2)
                extra = {}
                if pivot:
                    # Subtract the sum of squared distances to the disk centre,
                    # bounded by count*r^2. The reflected centre gives the cross term.
                    correction = int(count)*(2*(real-Fraction(1,2))**2-radius**2)
                    lower = Fraction(str(reflected_square.real.lower().fmpq())) + correction
                    upper = Fraction(str(reflected_square.real.upper().fmpq())) + int(count)*2*(real-Fraction(1,2))**2
                    extra["mirror_pivot_lower"] = str(lower)
                    extra["mirror_pivot_upper"] = str(min(upper, Fraction(0)))
                if contacts:
                    bounds = [_thousandths(v.real) for v in pressure]
                    if max(bounds[0][0]-bounds[1][1], bounds[1][0]-bounds[0][1]) <= 0:
                        continue
                    extra["pressure_bounds_1000"] = bounds
                return dict(**extra, centre=[str(real), str(height)], radius=str(radius),
                            pieces=pieces, prime_log_cutoff=cutoff, zero_count=int(count),
                            denominator=1000, count_interval=_thousandths(integral.real),
                            mirror_stable=stable,
                            fixed_lower_bound=int(count) % 2 if stable else 0)
    if contacts:
        raise ContourUnresolved("Could not certify both the count and strict pressure ordering.")
    raise ContourUnresolved(f"No certified integer for disk ({real}, {height}), radius {radius}.")


def pressure_contact(real, height, radius, first, second, receiving_radius):
    """Choose the larger certified width-one pressure on the designated disk."""
    contacts = (first, second)
    source = check_zeta_disk(real, height, radius, contacts=contacts)
    a, b = source['pressure_bounds_1000']
    chosen = first if a[0] > b[1] else second
    gap = receiving_radius - radius
    contains = gap >= 0 and (real-Fraction(1, 2))**2 + (height-chosen)**2 <= gap**2
    result = dict(source=source, contacts=list(map(str, contacts)), chosen=str(chosen))
    if not contains or source['zero_count'] != 1:
        return dict(result, status='request_unresolved')
    receiver = check_zeta_disk(Fraction(1, 2), chosen, receiving_radius)
    return dict(result, verifier=receiver, status=(
        'same_fixed_occurrence' if receiver['zero_count'] == 1 else 'receiver_unresolved'))


def signed_midpoint_103():
    """Count and weigh the uncut parent at S=1, including midpoint uncertainty."""
    from flint import acb, arb, ctx
    pieces = 16384
    groups = 16
    with ctx.workprec(112):
        half = arb(1)/2
        imaginary = acb(0, 1)
        circle_factor = 2*arb.pi()
        evaluate = _prime_zeta_evaluator(64, 8, isqrt(67**2 + 421**2)//4 + 1, Fraction(7, 4))
        corners = [acb(-3,-1), acb(3,-1), acb(3,1), acb(-3,1), acb(-3,-1)]
        count, first = acb(0), acb(0)
        samples = []
        for start, end in zip(corners, corners[1:]):
            step = (end-start)/pieces
            for j in range(pieces):
                z = start + step*(j+arb(half, half))
                value, derivative = evaluate(half + imaginary*(102+z))
                if value.contains(0):
                    raise ContourUnresolved("Boundary value contains zero.")
                weight = step*derivative/(circle_factor*value)
                count += weight
                first += z*weight
                samples.append((z,weight))
        if count.real.unique_fmpz() != 2 or not count.imag.contains(0):
            raise ContourUnresolved("Parent count does not certify two occurrences.")
        midpoint = first.real/2
        lo = int((4096*midpoint).lower().floor().unique_fmpz())
        hi = int((4096*midpoint).upper().ceil().unique_fmpz())
        ranges = []
        for k in range(groups):
            centre = arb(lo)/4096 + (k+arb(half,half))*(hi-lo)/(4096*groups)
            total = acb(0)
            for z, weight in samples:
                w = z-centre
                hand = (-(w-1)**2/2).exp() - (-(w+1)**2/2).exp()
                total += weight*hand**2
            if not total.imag.contains(0):
                raise ArithmeticError("Signed reading excludes the real axis.")
            ranges.append((int((1024*total.real).lower().floor().unique_fmpz()),
                           int((1024*total.real).upper().ceil().unique_fmpz())))
        return dict(window=[99,105], count=2, midpoint_offsets_4096=[lo,hi],
                    weighted_real_1024=[min(x for x,y in ranges), max(y for x,y in ranges)])


def check_double_pivots(low, high, minimum_pieces=256):
    """Read both labelled mirror pivots together on one stable double window."""
    window = _check_zeta_window(low, high, minimum_pieces, require_positive=False)
    lower, upper = window['discriminant']
    window['mirror_pivot_sum'] = [min(0, lower), min(0, upper)]
    return window


def check_zeta_double_cell(low=13, high=23, minimum_pieces=256, require_positive=True):
    return _check_zeta_window(low, high, minimum_pieces, require_positive=require_positive)


def _receipt_from_moments(window, a, b):
    """Use both roots of the original contour polynomial, with multiplicity."""
    if window['zero_count'] != 2 or not window['mirror_stable']:
        raise ValueError("A moment receipt requires a stable window with two original occurrences.")
    box = window['moment_box']
    scale = box['scale']
    low, high = map(Fraction, window['height_window'])
    origin = (low + high)/2
    def interval(key):
        return [Fraction(n, scale) for n in box[key]]
    s_lo, s_hi = interval('sum_re')
    c = min(b, max(a, origin + (s_lo+s_hi)/4))
    shift = 2*(c-origin)
    for key in ('sum_im', 'delta_im'):
        imag_lo, imag_hi = interval(key)
        if not imag_lo <= 0 <= imag_hi:
            raise ArithmeticError("A stable-pair moment excludes the real axis.")
    h = max(abs(s_lo-shift), abs(s_hi-shift))
    delta_lo, delta_hi = interval('delta_re')
    k = max(abs(delta_lo), abs(delta_hi))
    # Strictly outward even for a perfect square: the disk must be open.
    root_upper = Fraction(1+isqrt(floor(k*scale**2)), scale)
    w = (h+root_upper)/2
    left, right = c-a+w, b-c+w
    excess = (left+right)**2-(b-a)**2
    receipt = dict(window=window, anchors=[str(a),str(b)], source='prime_moments', status='both_retained',
                   centre=str(c), radius=str(w), centre_error=str(h), discriminant_bound=str(k),
                   outer_radii=[str(left),str(right)], squared_excess=str(excess))
    if delta_lo > 0:
        gap = Fraction(isqrt(floor(delta_lo*scale**2)), scale)
        receipt['height_gap_lower'] = str(gap)
        receipt['all_receipts_excess_lower'] = str(gap*(2*(b-a)+gap))
    return receipt


def check_released_pair(low, high, a, b, centre, radii, tolerance, depth=4, *, use_moments=False):
    """Count both original occurrences in inner disks and transport their squared excess."""
    low, high, a, b, centre, tolerance = map(Fraction, (low, high, a, b, centre, tolerance))
    if not (1 <= low < centre < high and a < b and a <= centre <= b
            and tolerance > 0 and depth >= 0):
        raise ValueError("Expected an interior centre, bracketing anchors, positive tolerance, and nonnegative depth.")
    budget_radius = min(Fraction(1), tolerance / (8 * (b-a+1)))
    requested = min(budget_radius, centre-low, high-centre)
    radii = list(dict.fromkeys([*map(Fraction, radii), requested]))
    if any(w <= 0 or centre-w < low or high < centre+w for w in radii):
        raise ValueError("Every proposed inner disk must fit inside the original height window.")
    report = dict(anchors=[str(a), str(b)], tolerance=str(tolerance), requested_radius=str(requested),
                  attempts=[], height_cuts=[], best=None)
    try:
        parent = _check_zeta_window(low, high, count_only=True)
    except ContourUnresolved as err:
        return dict(report, status='parent_unresolved', reason=str(err))
    report['window'] = parent
    if parent['zero_count'] != 2:
        return dict(report, status='not_double')
    best = None

    def try_disk(t, w):
        nonlocal best
        try:
            disk = check_zeta_disk(Fraction(1, 2), t, w)
        except ContourUnresolved as err:
            report['attempts'].append(dict(height=str(t), radius=str(w), status='unresolved', reason=str(err)))
            return
        count = disk['zero_count']
        if count > 2:
            raise ArithmeticError("A contained disk exceeds the certified parent count.")
        if count != 2:
            report['attempts'].append(dict(disk=disk, status='missing_occurrences'))
            return
        left, right = (t-a) + w, (b-t) + w
        excess = (left+right)**2 - (b-a)**2
        receipt = dict(window=parent, anchors=[str(a), str(b)], disk=disk, status='both_retained',
                       outer_radii=[str(left), str(right)], squared_excess=str(excess))
        report['attempts'].append(receipt)
        if best is None or excess < best:
            best = excess
            report['best'] = receipt

    for w in radii:
        try_disk(centre, w)
    if use_moments and (best is None or best >= tolerance):
        # Adapt rational output rounding to the requested squared excess.
        # Every enclosure below is obtained on the same original rectangle.
        scale = max(1024, ceil(16 / budget_radius**2))
        pieces = 256
        while pieces <= _MOMENT_PIECES[-1]:
            try:
                cutoff = 32 if pieces <= 1024 else 64
                window = _check_zeta_window(low, high, pieces, require_positive=False,
                                            moment_scale=scale, cutoff=cutoff)
            except ContourUnresolved as err:
                report['attempts'].append(dict(source='prime_moments', status='unresolved', reason=str(err)))
                break
            receipt = _receipt_from_moments(window, a, b)
            report['attempts'].append(receipt)
            excess = Fraction(receipt['squared_excess'])
            if best is None or excess < best:
                best, report['best'] = excess, receipt
            delta_lo, delta_hi = (Fraction(n, scale) for n in window['moment_box']['delta_re'])
            if delta_hi < 0:
                # A pair of real ordinates would have a nonnegative discriminant.
                report['negative_discriminant'] = dict(window=window, upper=str(delta_hi))
                return dict(report, status='certified' if best < tolerance else 'negative_discriminant')
            if best < tolerance:
                break
            # On this stable pair a positive discriminant is a squared height
            # gap. A cut can now verify different heights independently.
            if 'all_receipts_excess_lower' in receipt and Fraction(receipt['all_receipts_excess_lower']) >= tolerance:
                report['excess_obstruction'] = receipt
                break
            if delta_lo >= tolerance:
                break
            pieces = 4*window['pieces_per_edge']
    # A common height need not be rational. Relocate the trial centre by
    # counts of the same two labels, keeping both original anchors fixed.
    lo, hi = low, high
    for _ in range(depth):
        if best is not None and best < tolerance:
            break
        for cut in ((lo+hi)/2, (2*lo+hi)/3):
            try:
                left_window = _check_zeta_window(lo, cut, count_only=True)
            except ContourUnresolved:
                report['height_cuts'].append(dict(low=str(lo), cut=str(cut), status='unresolved'))
                continue
            count = left_window['zero_count']
            report['height_cuts'].append(left_window)
            if count == 1:
                return dict(report, status='distinct_heights', separating_cut=str(cut))
            if count not in (0, 2):
                raise ArithmeticError("Invalid count in a subwindow of a two-occurrence cell.")
            lo, hi = (lo, cut) if count == 2 else (cut, hi)
            break
        else:
            break
        if hi < a or b < lo:
            return dict(report, status='height_outside_anchors')
        t = min(b, max(a, (lo+hi)/2))
        w = min(budget_radius, t-low, high-t)
        if w > 0:
            try_disk(t, w)
    return dict(report, status='certified' if best is not None and best < tolerance else 'target_unmet')


def refine_by_disk(low, high, known, depth):
    """Replay the known singleton disks and find one disjoint fresh singleton."""
    low, high = Fraction(low), Fraction(high)
    if not (1 <= low < high and depth >= 1):
        raise ValueError("Expected an increasing positive height window and a positive search depth.")
    known = [(Fraction(t), Fraction(r)) for t, r in known]
    half = Fraction(1, 2)

    def disjoint(t, r, disks):
        return all(abs(t-s) >= r+q for s, q in disks)

    received = []
    for k, (t, r) in enumerate(known):
        if not (r > 0 and low <= t-r and t+r <= high and disjoint(t, r, known[:k])):
            raise ValueError("Known disks must be inside the window and pairwise disjoint.")
        cert = check_zeta_disk(half, t, r)
        if cert['zero_count'] != 1:
            raise ValueError("Each previously recorded disk must certify exactly one occurrence.")
        received.append(cert)

    parent = _check_zeta_window(low, high, count_only=True)
    before = parent['zero_count'] - len(received)
    if before < 0:
        raise ArithmeticError("Disjoint disk counts exceed their enclosing window count.")
    record = dict(window=parent, known=received, undecided_before=before)
    if before < 2:
        return dict(record, status='at_most_one', undecided_after=before)

    # Parity can certify existence before a particular slot is isolated.
    odd_witness = dict(region='window', residual_count=before) if before % 2 else None
    tried = 0
    for level in range(depth):
        width = (high-low) / 2**level
        r = min(width/2, Fraction(1, 4))
        for k in range(2**level):
            t = low + (k+half)*width
            if not disjoint(t, r, known):
                continue
            tried += 1
            try:
                cert = check_zeta_disk(half, t, r)
            except ContourUnresolved:
                continue
            if cert['zero_count'] == 1:
                return dict(record, status='fresh', fresh=cert, tried=tried,
                            undecided_after=before-1)
            if cert['fixed_lower_bound'] and odd_witness is None:
                odd_witness = dict(region='disk', certificate=cert)
    if odd_witness is not None:
        return dict(record, status='fixed_exists', odd_witness=odd_witness,
                    tried=tried, undecided_after=before)
    return dict(record, status='inconclusive', tried=tried, undecided_after=before)


def check_height_cut(low, cut, high):
    """Count both sides independently. Both contours certify a zero-free boundary."""
    if not (1 <= low < cut < high):
        raise ValueError("Expected three strictly increasing rational heights at or above one.")
    sides = [_check_zeta_window(a, b, count_only=True)
             for a, b in ((low, cut), (cut, high))]
    return dict(height_window=[sides[0]['height_window'][0], sides[1]['height_window'][1]],
                cut=sides[0]['height_window'][1], sides=sides,
                passed=all(side['zero_count'] == 1 for side in sides))


def find_height_cut(low, high, depth):
    """Search dyadic cuts of the original window. Only certified counts prune the search."""
    low, high = Fraction(low), Fraction(high)
    if low < 1 or low >= high or depth < 1:
        raise ValueError("Expected increasing heights at or above one and a positive search depth.")
    candidates = [(low, high)]
    attempts = []
    for _ in range(depth):
        next_candidates = []
        for left, right in candidates:
            cut = (left + right) / 2
            try:
                check = check_height_cut(low, cut, high)
            except ContourUnresolved:
                attempts.append(dict(cut=str(cut), counts=None))
                next_candidates.extend(((left, cut), (cut, right)))
                continue
            counts = [side['zero_count'] for side in check['sides']]
            attempts.append(dict(cut=str(cut), counts=counts))
            if check['passed']:
                return dict(status='split', attempts=attempts, certificate=check)
            if sum(counts) != 2:
                return dict(status='not_double', attempts=attempts, certificate=check)
            next_candidates.append((cut, right) if counts[0] == 0 else (left, cut))
        candidates = next_candidates
    return dict(status='inconclusive', depth=depth, attempts=attempts)


def check_received_moments():
    """Transfer a signed lower bound using only the moments of the receiving cell."""
    def interval(cell, key):
        return [Fraction(n, cell['denominator']) for n in cell[key]]

    def delta_bound(first, second):
        return max(abs(first[0] - second[1]), abs(first[1] - second[0]))

    attempts = []
    for pieces in (16384, 65536):
        old = check_zeta_double_cell(13, 23, pieces)
        new = check_zeta_double_cell(24, 31, pieces, require_positive=False)
        p = interval(old, 'first_centered')
        e = delta_bound(p, interval(new, 'first_centered'))
        f = delta_bound(interval(old, 'second_centered'), interval(new, 'second_centered'))
        lower = interval(old, 'discriminant')[0] - (2*f + 2*max(map(abs, p))*e + e**2)
        attempts.append(dict(pieces_per_edge=pieces, e=str(e), f=str(f), lower=str(lower)))
        if lower > 0:
            break
    return dict(source=[13,23], target=[24,31], passed=lower > 0, attempts=attempts)

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--right171-primes', type=Path, metavar='RECEIPT', help='test tile 171 with a prime-power sum and an absolute tail')
    modes.add_argument('--reflected-left-103', type=Path, metavar='RECEIPT', help='recheck the left edge from the reflected right half-plane')
    modes.add_argument('--contour-103', action='store_true',
                       help='export the four directed lower-density tables for the uncut [99,105] second moment')
    modes.add_argument('--zeta-disk', nargs=3, type=Fraction, metavar=('REAL', 'HEIGHT', 'RADIUS'),
                       help='count on a circular contour centred at REAL + i HEIGHT')
    parser.add_argument('--disk-pivot', action='store_true', help='include the unnormalised mirror pivot lower bound for --zeta-disk')
    modes.add_argument('--signed-midpoint-103', action='store_true', help='read the signed Hand on the uncut double cell')
    modes.add_argument('--pressure-contact', nargs=6, type=Fraction,
                       metavar=('REAL','HEIGHT','RADIUS','FIRST','SECOND','RECEIVING_RADIUS'),
                       help='compare two local Gaussian pressures and recount the receiving disk')
    modes.add_argument('--zeta-heart', nargs=6, type=Fraction, metavar=('LOW','HIGH','A','B','CENTRE','EPS'),
                       help='request a squared excess below EPS for both occurrences of the original window')
    parser.add_argument('--verify-precedent', type=Path, metavar='RECEIPT',
                        help='replay a successful precedent receipt against the supplied --pressure-contact request')
    parser.add_argument('--radius', type=Fraction, action='append', default=[],
                        help='also try this inner disk radius on the same cell and anchors')
    parser.add_argument('--moments', action='store_true',
                        help='recenter --zeta-heart from the two prime contour moments of the original window')
    modes.add_argument('--zeta-refine', nargs=2, type=Fraction, metavar=('LOW', 'HIGH'),
                       help='seek one new disjoint, mirror-fixed singleton disk in a window')
    parser.add_argument('--known-disk', nargs=2, type=Fraction, action='append', default=[],
                        metavar=('HEIGHT', 'RADIUS'), help='previous singleton to recheck for --zeta-refine')
    parser.add_argument('--pivot-pieces', type=int, choices=_WINDOW_PIECES,
                        help='minimum subdivisions per edge for --double-pivots')
    parser.add_argument('--newton-roots', action='store_true', help='use Newton identities and strict real brackets with --moment-block')
    modes.add_argument('--moment-block', nargs=3, type=int, metavar=('LOW','HIGH','COUNT'),
                       help='test the Hermitian form of all polynomial moments on a prescribed window')
    modes.add_argument('--double-pivots', nargs=2, type=Fraction, metavar=('LOW','HIGH'),
                       help='bound the summed mirror pivots on an uncut stable double window')
    modes.add_argument('--zeta-double', action='store_true', help='test the cell at heights 13 to 23')
    modes.add_argument('--zeta-transfer', action='store_true', help='compare centered moments of two successive double cells')
    modes.add_argument('--zeta-cut', nargs=3, type=Fraction, metavar=('LOW', 'CUT', 'HIGH'),
                       help='test for one zero index on each side of a supplied rational height cut')
    modes.add_argument('--zeta-search', nargs=2, type=Fraction, metavar=('LOW', 'HIGH'),
                       help='find a rational height cut by certified counts in the requested window')
    parser.add_argument('--cut-depth', type=int, default=4, help='maximum dyadic search depth')
    args = parser.parse_args()
    if args.newton_roots and not args.moment_block:
        parser.error('--newton-roots requires --moment-block')
    if args.pivot_pieces and not args.double_pivots:
        parser.error('--pivot-pieces requires --double-pivots')
    if args.disk_pivot and not args.zeta_disk:
        parser.error('--disk-pivot requires --zeta-disk')
    if args.verify_precedent and not args.pressure_contact:
        parser.error('--verify-precedent requires an independent --pressure-contact request')
    if args.known_disk and not args.zeta_refine:
        parser.error('--known-disk is used with --zeta-refine')
    if args.radius and not args.zeta_heart:
        parser.error('--radius is used with --zeta-heart')
    if args.moments and not args.zeta_heart:
        parser.error('--moments is used with --zeta-heart')
    if args.right171_primes:
        result = right171_prime_sum(json.loads(args.right171_primes.read_text(encoding="utf8")))
        print(json.dumps(result, indent=2))
        raise SystemExit(0 if result["passed"] else 1)
    elif args.reflected_left_103:
        reflected = reflected_left_103(json.loads(args.reflected_left_103.read_text(encoding="utf8")))
        print(json.dumps(reflected, indent=2))
        if reflected["passed"] != reflected["groups"]:
            raise SystemExit(1)
    elif args.contour_103:
        print(json.dumps(_check_zeta_window(Fraction(99), Fraction(105), 16384, moment_scale=1024,
                                            cutoff=64, second_edge_groups=256), indent=2))
    elif args.zeta_heart:
        low, high, a, b, centre, tolerance = args.zeta_heart
        print(json.dumps(check_released_pair(low, high, a, b, centre, args.radius, tolerance,
                                             args.cut_depth, use_moments=args.moments), indent=2))
    elif args.zeta_refine:
        print(json.dumps(refine_by_disk(*args.zeta_refine, args.known_disk, args.cut_depth), indent=2))
    elif args.signed_midpoint_103:
        print(json.dumps(signed_midpoint_103(), indent=2))
    elif args.pressure_contact:
        replay = pressure_contact(*args.pressure_contact)
        if args.verify_precedent:
            stored = json.loads(args.verify_precedent.read_text(encoding="utf-8-sig"))
            matches = json.dumps(stored, sort_keys=True) == json.dumps(replay, sort_keys=True)
            verified = matches and replay['status'] == 'same_fixed_occurrence'
            print(json.dumps(dict(verified=verified, status=replay['status'],
                                  precedent=replay['verifier'] if verified else None), indent=2))
            raise SystemExit(0 if verified else 1)
        print(json.dumps(replay, indent=2))
    elif args.zeta_disk:
        print(json.dumps(check_zeta_disk(*args.zeta_disk, pivot=args.disk_pivot), indent=2))
    elif args.zeta_search:
        print(json.dumps(find_height_cut(*args.zeta_search, args.cut_depth), indent=2))
    elif args.zeta_cut:
        print(json.dumps(check_height_cut(*args.zeta_cut), indent=2))
    elif args.zeta_transfer:
        print(json.dumps(check_received_moments(), indent=2))
    elif args.moment_block:
        low, high, count = args.moment_block
        if count < 1:
            parser.error('--moment-block needs a positive occurrence count')
        print(json.dumps(_check_zeta_window(Fraction(low), Fraction(high), cutoff=64,
                                            moment_scale=1000, block_size=count, reconstruct=args.newton_roots), indent=2))
    elif args.double_pivots:
        print(json.dumps(check_double_pivots(*args.double_pivots, minimum_pieces=args.pivot_pieces or 256), indent=2))
    elif args.zeta_double:
        print(json.dumps(check_zeta_double_cell(), indent=2))
    else:
        main()
