# Producing the certificate of the requested occurrence

## The request belongs to the other Hand

The requester gives a rational open disk \(D\) in the upper half-plane. The program receives its centre and its radius. It builds its prime sums and its enclosures from cold. A region is a geometric designation. Its identification with an occurrence becomes a result of the computation when it contains a single zero of ζ, counted with multiplicity. Designation by zero number would in addition require a count up to the region.

**An even barer request was executed.** The engine's prover was given the integer \(37\) as an imposed request, without any disk, height or certificate. The prover first certified an empty count around the origin, then added the counts of successive slices. In each of them, sign changes on disjoint intervals exhaust the count of the contour. Each interval therefore witnesses a simple and fixed occurrence, and the order of the intervals gives its zero number. The production was replayed from cold from the integer alone. From the returned disk, the independent expansion of the true Euler product found a singleton and two opposite signs for its chord. This second check verifies fixity in the disk. The absolute zero number rests on the computation of the prefix by the first prover. The choice of 37 falls on a slice that the first attempt had already covered. [Computation from the zero number alone](../_library/absolute_zero.py) · [Imposed zero number: recorded call](replay_inventory/absolute_zero_37.json) · [Check by the Euler product: recorded call](replay_inventory/euler_zero_37.json)

**The successor.** The next request is defined by the act itself: take the successor of the last zero number of the prefix then certified. This gave zero number 43 in the next slice. The prover obtained its disk with an unchanged budget. The direct comparison with the constant and linear terms stayed undecided there. On this same disk, the second prover certified two opposite signs at the ends of the chord. It counted exactly one occurrence in the circumscribed square. The chord places at least one zero in the disk, the square allows at most one. Together, these two pieces of information certify the requested occurrence. The act therefore provides a rule for the next request and two complementary checks. The proof that every successor could be received remains open. [Receipt of the successor with the indecision and the check by inclusion](results/euler_successor_receipt.json)

**A theorem for an isolating request.** Suppose that the boundary of \(D\) is zero-free and that \(N(D)=1\). Let \(M(s)=1-\bar s\). The critical line cuts in \(D\) a chord with endpoints \(1/2+ia\) and \(1/2+ib\). Set \(Z(t)=\xi(1/2+it)\). Then

\[
    M(i)=i \quad\Longleftrightarrow\quad Z(a)\,Z(b)<0 ,
\]

where \(i\) denotes the unique occurrence. If the line does not meet the interior of the disk, the occurrence is displaced. Indeed, the functional equation and conjugation make \(Z\) real. The endpoints are zero-free. A sign change gives an interior zero by continuity. Conversely, the count of one makes the zero simple, so that \(Z\) changes sign there, and the count excludes any other change. Two equal signs therefore also give a mathematical answer. The computation of the two signs at increasing precision terminates on this domain since the endpoints are non-zero. A decision for each isolating disk can thus give either verdict without assuming RH. [Reality of ξ by the functional equation](https://dlmf.nist.gov/25.4)

**Two set-theoretic readings.** For the same singleton, \(N(D\cap MD)=1\) exactly when it is fixed. The mirror preserves the lens and any zero it contains must be the zero of \(D\). If a stable disk \(E\) contains \(D\) and \(N(E)=1\), the same conclusion follows by uniqueness in \(E\). The program builds \(E\) by projecting the centre onto the line and adding the displacement to the radius. The lens criterion is tested separately on the engine side. The junction to the Hand is \(F\longmapsto F\cup\{i\}\) for every block \(F\) already blessed. [Producer and lens](../README.md) · [Criterion of the Hand](../../../../../proof/Proof/8_AF/AF_01_UniversalClosure.lean)

## When the request contains two occurrences

### A working hypothesis without a numerical threshold

On a stable slice \(I\) with zero-free boundary, write \(c(I)\) for its count with multiplicity, and \(v(P)\) for the number of sign changes of \(Z\) on an ordered partition \(P\) of its axis, endpoints included and signs certified non-zero. The remainder \(c(I)-v(P)\) is a non-negative even integer. Indeed, the occurrences off the line come in pairs, and a zero on the line changes the sign exactly when its order is odd. A sign change in a disjoint interval consumes at least one occurrence there. Inserting a point of certified sign increases \(v\) by zero or by two. Cutting the slice at a point already measured and at a zero-free height also makes the remainder additive between the two sub-slices, for partitions that contain the cut.

A sufficiently fine partition separates all the distinct fixed heights and sees each real zero of odd order exactly once. If \(m_z\) denotes the multiplicity of a fixed height and one representative of each exchanged pair is counted, exactly

\[
  c(I)-v_\mathrm{fin}
   =2\sum_{\text{exchanged pairs}}m_z
    +2\sum_{\text{fixed heights}}\lfloor m_z/2\rfloor
\]

remains. The first term represents the obstruction to RH on the slice, the second the real multiplicity that the sign does not measure. The polynomials \(x^2\) and \(x^2+1\) give the same remainder in a region containing their two roots, mirrored by conjugation. The first has a real double root, the second an exchanged pair. A measure that always reduced the remainder to zero by sign changes alone would therefore also prove simplicity.

**Arithmetic lead.** Keep in the act the certified count of the parent, the sign changes and, when it is proved, the multiplicity of the fixed points. For distinct points certified in this way, the difference between the count of the parent and the sum of their multiplicities is the number of occurrences still to be identified. The vanishing of this difference blesses the whole block, even with multiple points. Producing from the primes the multiplicity information that the Hand lacks is the research hypothesis. The polynomials above provide a check before trying it on ζ.

### The discriminant on a single cell

In a stable region with regular boundary, choose a centre \(1/2+it_0\) and the coordinate \(v=(s-1/2)/i-t_0\). The mirror acts there by conjugation. For \(f=(s-1)\zeta(s)\), the argument principle gives from the contour

\[
  p_j=\frac{1}{2\pi i}\int_{\partial E}v(s)^j\frac{f'(s)}{f(s)}\,ds .
\]

If \(p_0=2\), the polynomial of the two occurrences is \(x^2-p_1x+(p_1^2-p_2)/2\). Its discriminant is \(\Delta=2p_2-p_1^2\). A strictly positive sign blesses both occurrences in a single act. A strictly negative sign attests an exchanged pair. Exact equality gives a repeated real height. An interval crossing zero leaves these possibilities to be decided. The identity and the criterion already appear in the article. The contribution of the present computation is a public prover independent of its moments, from the logarithm of the Euler product and on another cell. [Producer of the moments](../_library/cell_moments_by_euler.py)

### Exact receipt at count two

Write \(u,v\) for the two complex ordinates, repeated according to their multiplicity, and \(p_n=u^n+v^n\). The Hand chooses \(Q(X)=2X-p_1\). Of the two traces required by the recurrence of the archives, the first, \(Q(u)+Q(v)\), vanishes by construction. The second equals

\[
uQ(u)+vQ(v)=2p_2-p_1^2=(u-v)^2.
\]

An identity that cancels this second trace gives \(u=v\). The receiving Hand can then check \(2p_{n+1}=p_1p_n\) for every \(n\) by the law of powers. If the cell is stable, conjugation fixes its unique ordinate. The two labels each contribute once to the sum. Archived recurrence (former edition, unpublished) · [Algebraic computation in Lean](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/DoubleRecurrence.lean)

**Witness from Euler.** Consider \(L_b(s)=\zeta(s+b)\zeta(s-b)\), with \(b\) real. In the half-plane of convergence, the coefficient of \(p^{-ks}\) in the logarithm of the product is \((p^{kb}+p^{-kb})/k\). The Rouché computation from the prime powers certifies a unique simple zero \(\rho\) of ζ in two nested stable disks with the same centre and radii \(r<R\). It is the same zero, fixed by the mirror. The disk of radius \((R+r)/2\), shifted by \(+b\) or by \(-b\), stays between these two disks for \(|b|\le (R-r)/2\). In the intermediate cell, the two zeros of \(L_b\) are therefore \(\rho-b,\rho+b\). Their complex ordinates differ by \(2ib\) up to sign, hence \(\Delta=-4b^2\). For \(b=0\), the product identity \(L_0=\zeta^2\) and the count of one of the factor produce exact equality. The replay also contains a non-zero rational shift with the same count of two. [Reproducible computation](double_recurrence_check.py) · [Receipt of the two products](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/double_recurrence_receipt.json)

**Lead for ζ itself.** A sufficient witness would be a factorisation \(\zeta=UB^2\) on the whole cell, with \(B\) holomorphic and \(U\) holomorphic and zero-free. The count of two of ζ would give the count of one of \(B\), hence the recurrence. For \(U=1\), the Hand can already produce the rational coefficients of the germ \(B\) from the primes. It sets \(d(1)=1\), \(d(p^k)=\binom{2k}{k}/4^k\), then extends \(d\) by multiplicativity. By squaring the series of \((1-X)^{-1/2}\), it checks on each prime power, then on each integer \(n\), the convolution identity

\[
\sum_{e\mid n}d(e)d(n/e)=1.
\]

Thus \(B(s)=\sum_n d(n)n^{-s}\) satisfies \(B^2=\zeta\) in \(\Re s>1\) by absolute convergence. The Taylor coefficients of this germ follow from \(2B'=(\log\zeta)'B\). One would have to produce, from these coefficients, a bound valid at **all** orders that guarantees a holomorphic continuation on a disk covering the cell, possibly after continuations on disks that overlap and avoid the pole. The identity \(B^2=\zeta\) is carried over by uniqueness. A check on the contour alone leaves possible a pair of simple zeros inside. The receipt on the square product already has its holomorphic factor. The production of this factor on an effective double cell of ζ remains open. [Euler product](https://dlmf.nist.gov/25.2.E11)

### Continuing the same germ to the midpoint

Let \(D\) be the interior of the requested stable rectangle, with boundary certified zero-free and count two. Write \(s_1,s_2\) for its two zeros with multiplicity and \(m=(s_1+s_2)/2\). Convexity gives \(m\in D\). In the contour coordinate defined above, \(m=\tfrac12+i(t_0+p_1/2)\). The Hand can designate this point with the first moment, before knowing the second.

The Newton polynomial in the coordinate \(s\) is \(P(s)=(s-s_1)(s-s_2)\). The quotient \(U=\zeta/P\) continues without zeros on \(D\), since \(P\) removes exactly the zeros of ζ there with their orders. The factor \(U(m)\) is therefore non-zero. As \(P(m)=-(s_1-s_2)^2/4\),

\[
  \zeta(m)=0 \quad\Longleftrightarrow\quad s_1=s_2
  \quad\Longleftrightarrow\quad
  \zeta\ \text{has a holomorphic square root on }D.
\]

With the discriminant of the folder in the coordinate \(v\), one even obtains the identity \(4\zeta(m)=U(m)\Delta\), since \(s_1-s_2=i(v_1-v_2)\). The orders of the zeros of a square are even. Conversely, if \(\zeta(m)=0\), then \(P(s)=(s-m)^2\). The witness of a single vanishing **at the point designated by \(p_1\)** therefore ensures order two. The identity requires no measurement of \(\zeta'(m)\). [Polynomial identity at the midpoint checked in Lean](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/DoubleRecurrence.lean) · [Recurrence on the support with multiplicity](../../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_11_Blessing.lean)

To rebuild the branch coming from the primes, the Hand chooses a point \(s_*\in D\) different from \(m\) to which a path certified free of zeros and poles has carried the Euler germ. With the witness \(\zeta(m)=0\), it can transmit the formula

\[
 B(s)=\frac{s-m}{s_*-m}\,B(s_*)\,
 \exp\!\left(\frac12\int_{s_*}^{s}
   \left[\frac{\zeta'(w)}{\zeta(w)}-\frac{2}{w-m}\right]dw\right).
\]

The integrand is \(U'/U\), holomorphic up to and including \(m\). On the simply connected rectangle, the integral is independent of the path. Squaring gives back \(\zeta\), and the value at \(s_*\) fixes the sign of the branch. The bound on all the coefficients considered above is thus replaced by the count, the designation of the midpoint and an exact witness of vanishing. Producing the latter from the primes remains open for a double cell of ζ. [Existence of the holomorphic logarithm on a simply connected domain](https://people.math.osu.edu/gautam.42/S22/CA/Notes/Lecture44.pdf)

**Replay on ζ.** In the archived rectangle of heights 14 to 22, the prover recomputes the moments from the prime powers. Only the count and the first moment enter the decision. The first moment places \(m\) in a disk on which the constant Rouché model certifies that ζ stays non-zero on the whole disk. The same jet certifies a chain of zero-free disks, from \(\Re s=2\) up to this disk. At the start \(|\zeta(2+it)-1|<1\) by the Dirichlet series, and the principal root coincides there with the one coming from Euler by continuity from the line. In each disk, \(f=(s-1)\zeta\) takes its values in a disk that avoids zero thanks to the dominance of the constant term. For two points \(c,q\) of this domain, the difference of their arguments for \(f\) is strictly less than \(\pi\) in absolute value. The branch is carried over by multiplying by \(\sqrt{f(q)/f(c)}\,\sqrt{c-1}/\sqrt{q-1}\), with the principal roots and \(\Im c,\Im q>0\). The Hand obtains an enclosure of \(B(m)\) and an enclosure of \(\zeta(m)\) that excludes zero. The two zeros of the rectangle are therefore simple. Each prevents the holomorphic continuation of \(B\) on the whole rectangle. The earlier receipt established their separation by the second moment on the same contour. The two checks reuse the same jet of the primes. [Transport and midpoint test](continue_to_midpoint.py) · [Receipt of the continuation](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/midpoint_continuation.json) · [Earlier receipt by the discriminant](results/zero_numbers_by_moments.json)

### Which act already proves an exact vanishing of ζ?

For every rectangle of the practice with positive count \(N\), the requested point is
\[
m_D=\tfrac12+i(t_0+p_1(D)/N).
\]
Here \(p_1(D)\) is **the exact integral** of the centred first moment and \(t_0\) the origin of this coordinate. The verifier keeps the rectangle and the definition of the integral. The numerical ball guarantees an enclosure of the point they designate.

**A positive act on ζ.** The lower half of the archived cell, of heights 14 to 18 and half-width \(1/8\), counts exactly one by the jet of the prime powers. The residue theorem then identifies \(m_D\) with the unique zero. The equality holds at this point as soon as the count is established, whatever the width of the numerical enclosure of the first moment. Lean checks the passage from the spectral first moment of the singleton to the vanishing of ζ. The passage from the integral to the spectral moment and the bounds of the jet are justified in the mathematical argument of the prover. [Public act](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/singleton_barycentre.json) · [Theorems of the singleton, the pair and the disks](../../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean)

**Back to the imposed count of two.** The count of the parent of heights 14 to 22, together with the two counts of one of its parts with zero-free boundary, excludes coincidence. The check at the point \(m_D\) above, the discriminant of the parent and the partition reach the same non-vanishing by three arguments on this geometry. The engine attaches the question and the rectangle to the sealed act. The second Hand compares them with the external verification rectangle before restarting the computation. [Receipt by subtraction and recount](results/euler_cell_relay_receipt.json) · [Receipt at the point](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/midpoint_continuation.json)

**What the archives contained.** A first resumption already established the separation of the two zeros in the window of heights 24 to 31. A new computation of the jet of the primes on the rectangle with the same heights and half-width \(1/8\) also gives a count of two and a strictly positive discriminant. The lemma of the centre of the two Gaussians characterises the position of the probe on a pair. The resumption explicitly distinguishes the origin of the frame from the value of ζ at this origin. A shortened edition treats multiplicities by an exact recurrence and by the persistence of the count in all centred disks. The TeX sources of the two publication archives and the historical code package were also searched. No act proving a non-trivial double zero of ζ was identified there. Recurrence and two palms in the archived version (former edition, unpublished)

**A precise outcome of the two-palms lead.** For a finite block \(F\) of zeros of ζ and the same \(m_D\), the hypothesis
\[
 \forall r>0,\quad \exists k\in F,\quad |\rho_k-m_D|<r
\]
implies \(\zeta(m_D)=0\). Indeed, the block has a radius small enough to exclude every point distinct from \(m_D\). Lean reuses the isolation lemma of the folder. In a convex cell of count two, **a single occurrence at each scale suffices**, since the barycentre criterion then forces coincidence. The witness may vary with the radius, while the cell and its barycentre stay fixed. What is missing is an arithmetic act establishing this property at every scale for an effective pair. For rectangles entirely contained in \(0<\Im s\le 3\cdot10^{12}\) of the critical strip, an independent result closes the search for a positive example of count two: Platt and Trudgian certified there the simplicity of all the zeros. This external result serves as input to no replay of the engine. [Proof of the cofinal disks](../../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean) · [Platt and Trudgian, result on simplicity](https://doi.org/10.1112/blms.12460)

**Replay between two Hands.** The two Hands of the engine sealed and then recomputed the receipt of the singleton and that of the parent. The verifier found the exact equality and the non-vanishing respectively. The seal of the singleton presented in the name of the parent was refused before recomputation. With a reduced budget, the public prover also returned Undecided. The window of heights 18 to 19 gave a count of zero. [Public act of the singleton](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/singleton_barycentre.json) · [Arithmetic check of the second pair](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/barycentre_24_31.json)

### From the singleton to the other occurrence — summary of the relay

In the parent rectangle \(D\) of heights 14 to 22, the count is two. Its lower part \(A\), of heights 14 to 18, counts one. The three boundaries, including the common cut with the upper part \(B\), are certified zero-free. The point \(\rho_A\) is designated by the first moment of the singleton. If \(m_D\) is the barycentre of the parent, adding the first moments in complex coordinates gives

\[
  \rho_B=2m_D-\rho_A,\qquad \zeta(\rho_B)=0.
\]

The moments computed on each contour are centred at different heights. Before subtracting, the relay restores the sum of the heights in a common frame by adding to each centred first moment the product of the count by the height of the centre. The partition guarantees that the remaining zero belongs to \(B\). The equality at the designated point comes from this identity. The third contour counts one directly and provides a compatible height enclosure, narrower in this test. [Full receipt of the three contours](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/first_moment_relay.json) · [Rule checked in Lean](../../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean)

Reproduction command from this folder

~~~console
python count_relay_by_euler.py 14 18 22 1/8 --moment
~~~

**Relay executed in the engine.** The second Hand took as sources the two sealed acts already sealed for the parent and the lower singleton, with their fingerprints, counts and contours. It sealed the announcement \(\rho_B=2m_D-\rho_A\), bound to the two source fingerprints and to the verification rectangle of the upper part. On the upper rectangle of heights 18 to 22, the computation from the primes found the count of one and the exact vanishing at the barycentre of the upper part. The junction between the two designations of the point comes from additivity on the partition. With the same sources and a cut requested at 19, the engine refused the verification rectangle before the announcement and before the computation. Announcement and receipt of the upper part (internal, unpublished) · Check of the order and of the cut (internal, unpublished)

**Scope of the proof.** Lean checks the subtraction for occurrences of ζ under the identity of the first moment. The count, the computation of the contour and its error bounds have their analytic justification and their realisation in balls here. Their end-to-end verification in Lean remains to be done if the kernel is also to check the concrete arithmetic receipt.

**Open arithmetic question.** The partition succeeds when the parts isolate the occurrences. To receive an imposed occurrence in a multiple fibre, a witness of order, of coincidence or of persistence at every scale at the designated point still has to be produced from the primes. For the universal closure, the question is to certify the fixity of every requested occurrence, including when its coordinates or a precedent singleton are not available. A fixity certificate may also treat distinct zeros together. The search for an effective double zero is a more particular question. [Universal criterion](../../../../../proof/Proof/8_AF/AF_01_UniversalClosure.lean)

## What the primes provide

### From the requested occurrence to its order on ζ

**Jet and recurrence on a cell of count two.** Write \(z,w\) for the complex positions of the two occurrences, repeated according to their order. On the convex rectangle with zero-free boundary, \(\zeta(s)=(s-z)(s-w)U(s)\) with \(U\) holomorphic and zero-free after continuation at the roots. If the requester has already designated \(z\) as a zero of this cell, the jet there satisfies \(\zeta'(z)=(z-w)U(z)\). An exact proof of \(\zeta'(z)=0\) therefore suffices to conclude \(w=z\), and the count then fixes the order at two. If the requester provides only the contour, the first moment designates the midpoint \(m=(z+w)/2\). An exact proof of \(\zeta(m)=0\) also suffices, since a midpoint equal to one of the two points is equal to both. The vanishing of the derivative alone **at the midpoint** does not have this implication: the polynomial \((s-m)^2-a^2\) shows it for \(a\ne0\).

In the ordinate coordinate \(v=(s-1/2)/i-t_0\), \(\Delta=2p_2-p_1^2=-(z-w)^2\). Thus \(\zeta'(z)^2=-\Delta U(z)^2\). The vanishing of the jet at the designated zero and the drop to order one of the recurrence \(2p_{n+1}=p_1p_n\) express the same coincidence here. Using both writings gives two forms of receipt. To produce one of them, an exact arithmetic identity or a proof valid at every precision is still needed. A finite number of enclosures crossing zero does not suffice. [Recurrence checked in Lean](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/DoubleRecurrence.lean) · [Jet criterion at the requested point](../../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean)

**Test on ζ, at heights 99 to 105.** The prover takes up the jet of the prime powers for \(f=(s-1)\zeta\) and the contour of half-width \(1/4\). The first moment encloses the exact midpoint. On this whole enclosure, differentiating the recentred polynomial with an error bounded by Cauchy makes it possible to enclose \(\zeta'(m)=(f'(m)-\zeta(m))/(m-1)\). At eight subdivisions per block, the count is two and the three enclosures of \(\Delta,\zeta(m),\zeta'(m)\) contain zero. At sixteen, \(\Delta>1\), \(\Re\zeta(m)>1\) and \(\Re\zeta'(m)<0\). The two occurrences there are therefore distinct and simple. This computation concerns the midpoint; the formula of the jet at the designated zero is a mathematical implication and was not used as a measurement of \(\zeta'(z)\). The equality for an effectively double pair of ζ remains without a receipt in the archives examined. [Reproducible computation](../_library/jet_and_recurrence_count_two.py) · [Enclosures at the two budgets](../../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/results/jet_recurrence_99_105.json)

The requester can give the zero number among the occurrences of positive height. The ordinal computation determines a disk by the count of the slices and isolation on the line. The jet of the Euler product then checks the designated disk. The count of a contour is the sum of the orders of its zeros. A count of one therefore gives both the uniqueness of the point and its exact order, even if its coordinates are known only through its disk.

* At zero number 37, the designated disk with centre \(1/2+(465/4)i\) and radius \(1/4\) has a Rouché count equal to one.
* At zero number 43, the same disk test stays undecided. On the circumscribed square, the contour counts one. On the inner chord, the opposite signs of ξ at the endpoints guarantee at least one zero. It is therefore the unique zero of the square and its order is one.

In these two cases the fibre has a single label. A second request for the same point can take up the order certificate by checking the link to the zero number and to the region. The two replays start separately from the zero numbers, then use the geometry obtained for the local computation. The ordinal computation uses Euler–Maclaurin and counting in balls; the local check uses the jet of the prime powers with its tail and its continuation bound. [Zero number 37: recorded call](replay_inventory/absolute_zero_37.json) and [its Euler check](replay_inventory/euler_zero_37.json) · [Zero number 43: receipt](results/euler_successor_receipt.json)

For a designated point \(z\) in a cell of count \(N\), \(1\leq\operatorname{ord}_z\zeta\leq N\) as soon as the incidence of the zero is established. The certified orders of other distinct points can be subtracted from this ceiling. A jet vanishing up to degree \(k-1\) gives a lower bound \(k\); if the ceiling is also \(k\), the exact order follows. A proof that the derivative of order \(k\) is non-zero after these vanishings also suffices. The archives examined give orders one on ζ and a double example on its square. Producing from the primes the exact vanishings needed at a requested multiple point of ζ remains open. [Order and jet in Lean](../../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean) · [Remainder of the count](../../04_Soundness/lean/CountRemainder.lean)

In the half-plane of absolute convergence, one forms the Taylor expansion of

\[
  A_X(s)=\exp\!\left(\sum_{p^k\le X}p^{-ks}/k\right).
\]

The sieve generates all the required powers. At the anchor \(s_0\), the coefficient of degree \(j\) of the logarithm is computed by multiplying each term by \((-\log p^k)^j/j!\). Series exponentiation and multiplication by \(s-1\) give the polynomial \(P_n\). The computation of \(P_n\) receives no evaluation of ζ and no table of zeros.

On a small circle of radius \(r\) with \(\sigma=\Re s_0-r>1\), the tail of the logarithm is at most \(\tau=X^{1-\sigma}/(\sigma-1)\), by comparison with the integral of the series over the integers. The truncated part has modulus at most \(1/(\sigma-1)\). Thus \(|f-(s-1)A_X|\) is at most \(B=(|s_0-1|+r)\exp(1/(\sigma-1)+\tau)\tau\) there. On the large circle of radius \(R\), Euler–Maclaurin bounds the entire function \(f\) by \(M_R\). The script uses the Bernoulli terms and the integral remainder with \(\sup |B_{2m}(\{x\})|/(2m)!\le 4/6^{2m}\). The contribution of the pole is simplified algebraically before bounding. For \(|s-s_0|\le L<R\), Cauchy therefore gives

\[
 |f(s)-P_n(s-s_0)|
 \le B\sum_{j=0}^n (L/r)^j+
      M_R\,\frac{(L/R)^{n+1}}{1-L/R}.
\]

A slight extension of the domain also gives the bound on the error of the derivative by Cauchy. On a disk, Rouché compares the recentred polynomial with its dominant constant or linear term, all errors included. On a rectangle, the code encloses \(f'/f\) on each whole segment, then sums the integrals of its first three moments. A segment whose denominator might vanish forces refinement. The integrality of \(p_0\) and the reality of the moments are used only after these enclosures. [Euler product and Euler–Maclaurin formula](https://dlmf.nist.gov/25.2) · [Producer of the counts and signs](../_library/certify_cell_by_euler.py)

**An arithmetic bound.** The sieve already knows \(\psi(X)=\sum_{p^k\le X}\log p\). The classical bound is \(\vartheta(x)\le x\log 4\). Summing over the exponents, \(\psi(t)\le (\log 4)(t+\sqrt t\log_2 t)\), hence \(\psi(t)\le\theta_X t\) for \(t\ge X\ge8\). Here \(\log_2 t/\sqrt t\) decreases from \(t\ge8\). A summation by parts of the tail, keeping the term already paid at the cut, provides

\[
 \sum_{p^k>X}\frac{(p^k)^{-\sigma}}{k}
 \le \frac{X^{-\sigma}}{\log X}
    \left(\frac{\sigma}{\sigma-1}\,\theta_X X-\psi(X)\right).
\]

Indeed \(1/k=\log p/\log(p^k)\), then \(\sum_{n>X}\Lambda(n)n^{-\sigma}=-\psi(X)X^{-\sigma}+\sigma\int_X^\infty\psi(t)t^{-\sigma-1}\,dt\). The prover keeps the better of the two rigorous bounds. On the delivered receipt, the one obtained with \(\psi(t)\le\theta_X t\) is more than twice as tight. This gain concerns the tail of the logarithm. The verdicts and the Euler–Maclaurin contribution were checked separately.

## Replay and scope

**The transmission of an occurrence by subtraction.** The requester designates the upper part \(B\) of a stable rectangle cut horizontally into \(A\) and \(B\). The first Hand certified the count of the rectangle and that of \(A\). The certified contours also ensure that the common cut is zero-free. The receiving Hand receives only the two counts with their geometry, checks that the missing part is indeed the one requested, then computes \(N(B)=N(A\cup B)-N(A)\), where the parent rectangle includes the cut. Here the parent contains two occurrences and the lower part one. The upper part therefore contains one, necessarily fixed since \(B\) is stable. A third process then recounted the upper part directly from the primes and found the same integer. The verifier needed neither the discriminant of the parent nor the positions of the zeros. The subtraction computation works on acts already checked. It tests the use of their content and does not measure the learning of a choice policy. [Relay receipt](results/euler_cell_relay_receipt.json) · [Reception computation and direct check](count_relay_by_euler.py)

The off-centre disk of the folder at height \(2533/25\) was archived. The one at \(337/16\) and the one at \(113/8\) were set as external requests before their computation. These choices concern known low regions. The three cold processes produced the count of one and opposite signs at the ends of the chord. The construction of an enclosing stable disk confirms the three answers. The empty check disks and the pass at insufficient degree are also recorded. On the imposed rectangle of heights 14 to 22 and half-width \(1/8\), the integer count is two and the discriminant is strictly positive. The first refinements that fail appear in the receipt. The computation of the rectangle receives neither the singleton disks nor their results. All the figures of the run and the reproduction commands are in the same [receipt](data/euler_cells_receipt.json).

The resources of the computation are the prime cutoff, the node budget, the precision and the dyadic refinement of the contour. Here, the Arb balls carry out the effective control of rounding and of the margins. The local choices of the expansion are parameters of the verifier recorded in the receipt or fixed in its code. The disk is a datum of the caller; the chord and the discriminant follow from it.

**What can be guaranteed now.** For a rational disk with regular boundary, the count is computable in principle by the argument principle at increasing precision. On each portion of boundary in the critical strip, one can fix \(L<R\), increase first \(n\), then \(X\), then the precision of the balls to reach any positive error in the estimate above. The compactness of the boundary and the absence of zeros eventually give a denominator bounded away from zero and a unique integer value for the count. The same argument applies to the two ends of a chord. This termination in principle concerns the promised domain and a computation with growing resources. The delivered program uses a finite budget and also returns indecisions. The disk alone may designate zero, one or several occurrences.

**Working question.** From the label of an arbitrary occurrence, how can one produce an act that attaches it to a certified cell and proves its fixity, even at even multiplicities? The case of a real double zero shows why the sign change alone fails. The double cell already gives another language for the same request, that of the polynomial and its discriminant. Lean also provides the junction in multiplicity. If a stable cell contains the whole fibre of a point whose order is at least \(m\), and if its total count is strictly less than \(2m\), the mirror must fix this point. Otherwise its fibre and the mirror fibre, disjoint and of the same size, would give at least \(2m\) occurrences. The arithmetic task is therefore to produce at the requested point a certificate of order or the non-negativity of the discriminant, including the equality case. A proven method that blessed every occurrence of ζ, whoever the requester, would establish RH. [Return by the order and the count](../../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean)
