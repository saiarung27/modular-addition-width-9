# A proposed obstruction for two pure doublets

December 21, 2026. This is a new paper argument for Target B of the three-factor note. It assumes the grouped four-pole description there. Please check especially the pole multiplicities and changes of variable. The accompanying exact arithmetic check verifies identities, not their applicability. No conclusion about Target A follows.

## 1. A unique polynomial pair

Use the notation of (4) of the three-factor note. In this proof subscripts 0,1,2 on f refer to the three labels l_j = 1+3j, after a unit relabeling so that [l_0] is the pair without pure columns. We have 2l_j = −l_{j−1} cyclically. A bar on a function means coefficient conjugation with the variable unchanged.

Initially take a real projective coordinate in which the four poles and seven nodes are finite. Let D be the product of the four distinct pole factors, G the seven-node polynomial. Use degree bounds as homogeneous degrees so that real projective coordinate changes are allowed. Seek polynomials A,B of degree at most two with A=rB at the seven nodes. Write

    P_x = D ( f_0 bar(f_1) + f_1 bar(f_2) + f_2 bar(f_0) )

and define P_y with the right residues. Both are nonzero by evaluation at the complex pole belonging to l_0. The order −3 equations give a nonzero pair with B=P_x, and a pair with A=P_y, using half the order −3 row. Conjugation also gives solution pairs.

For any nonzero such pair put F_l = sum_{v+w=2l} f_v f_w in the original six-label convention. On the left form the six polynomials

    L_l = D² [ A F_l − B C_l/(t−z_l)² − B Q_l/D ] / f_{2l}.

Here f_{2l} uses the actual doubled label. All L_l have degree at most nine and take identical values at the seven nodes by removing the common bias. Thus every difference divided by G is a polynomial of degree at most two. At each of the four poles the vector of evaluations of L_l/G has a possible nonzero entry only at the pole belonging to l. In fact the doubled label has a different pole and the leading coefficient is proportional to A(z_l) a_l² − B(z_l) C_l. All cross terms have at most simple poles since two distinct labels at the same real pole are opposites, summing to zero.

Call a pole lost if all entries there vanish. At a complex pole this means A vanishes. At a real pole it means both A and B vanish, since C_l/a_l² and its conjugate are nonreal and distinct. If h positive poles were lost, the evaluation vectors of differences would span 4−h dimensions since one zero vector is available. But quadratics vanishing at those h poles have dimension 3−h. Here h ≤ 2 since A cannot be identically zero for a nonzero pair. This contradiction excludes every loss. Applying the same argument on the right, exchanging A,B, also excludes zeros of B at the two complex poles.

Evaluation of A at one fixed complex pole is thus injective on the solution-pair space. The space has dimension one. In particular we may take real A,B, proportional respectively to P_y,P_x. Each P is proportional to its own coefficient conjugate. No real pole is a common zero of A,B.

## 2. Two identities at the real labels

For l=l_1 or l_2 the quotient of (L_l − L_{−l}) by G vanishes at the other three poles and has degree at most two, so it vanishes identically. Clear the two denominators f_{±2l} in this equality. The expression

    W_l = F_l f_{−2l} − F_{−l} f_{2l}

is then subject to A W_l = B V_l as a rational identity, where V_l is the corresponding difference with the correction and Q/D terms. At each sample r W_l = V_l also holds.

At a root of B away from poles, W_l vanishes with at least the multiplicity of that root. Indeed A and B can share a factor only at a sample, and their common multiplicity there is at most one. Otherwise dividing by that factor, or by one copy of it at a multiple common zero, would give a second solution pair. At a common sample root s, cancel one copy from A,B. The values of the reduced pair there cannot obey the sample equation, again by uniqueness. Comparing the reduced identity and the actual sample equation gives W_l(s)=V_l(s)=0. If B has a double zero there and A has a simple zero, the reduced identity now gives a second order zero of W_l. This covers all common-zero cases.

## 3. A convenient homogeneous coordinate

Exchange X and Y if necessary so that P_x does not vanish at the first real pole (label 1 in the cyclic indexing). Send the first real pole to zero and the second to infinity. Rescale the common envelope of the left functions and the real coordinate to write

    f_1=a,     f_2=b t,     f_0=(a²/b) x,     x=h t/(t−p),
    |a|=|b|=1,     y=bar(x),     K=(b/a)^3,     M=(a^4/b)^2,     V=K² M.

Here p is nonreal and h is nonzero. This normalization follows by dividing every left entry by the common real function that makes f_1 constant of modulus one. The ratio f_2/f_1 has its zero at the first real pole and its pole at the second. The ratio f_0/f_1 vanishes at zero and has one nonreal simple pole. The common envelope is nonzero at regular nodes. In these coordinates P_x, up to a nonzero scalar, is the homogeneous quadratic represented by

    P(t) = (t−p)(t−bar(p)) [ x + t + K t y ] / t.

This follows by substitution into the three-term sum and clearing the original four distinct factors, including the pole at infinity. In particular P(0) ≠ 0. This is where the initial exchange of X and Y is used, and it is needed: the case M = 1 of Section 4 fails without it. The conjugate polynomial is proportional to P. The expressions W_{l_1} and W_{l_2} in the new envelope are, up to nonzero scalars,

    F = M x(1+2t x) − y(1+2t y),
    J = V(t²+2x/K) − (t²+2K y).

Both vanish modulo P at every finite root with multiplicity.

### Infinity

If P has a root at infinity its leading coefficient gives h=−K. Since B vanishes at that real pole and A does not, the leading pole comparison for the differences of opposite labels forces both leading terms of the bias-free differences to agree there. Explicitly F/t and J/t² must tend to zero. To see the powers, return to a local variable w=1/t. The ordinary functions with a pole at w=0 have f_2=b/w and f_0,f_1 regular and nonzero. In the first opposite-label difference the quadratic sums have at most a simple pole and division by f_{±l_0} is regular. Its correction is regular and its Q/D term has at most a simple pole multiplied by a vanishing B. In the second difference the sums have a double pole, and multiplication by B removes the double pole of the correction. Clearing the regular denominators gives the asserted limits. They imply M K^4 = 1 and V = 1, hence K²=M=1. But J then forces x=y at every finite root, impossible at finite nonzero t since h=−K is real and p is nonreal. Nor can P have a double root at infinity. With h=−K and K²=1 its linear coefficient is −bar(p)−K, nonzero. Thus P has two finite roots counted with multiplicity.

## 4. An elimination in the two phases

Modulo P we have

    x+t+K t y = 0,     y+t+t x/K = 0.

At t=1 or −1 these are compatible only for K=t. If K²≠1, both 1−t² and t are invertible modulo P. The two equations yield

    x=t(Kt−1)/(1−t²),     y=t(t/K−1)/(1−t²).

Substitute in F,J. The following polynomials must share the quadratic P, with multiplicities.

    f = 2(K² V−1)t^4 + 5K(1−V)t³ + 3(V−K²)t² + K(V−1)t + K²−V
    g = (1−V)t³ + 3(V−1)t + 2K(1−M).

If V=1, g forces M=1, contrary to K²≠1. If M=1, then g = (1−V)t(t²−3), whose roots are 0 and ±sqrt(3). Since P(0)≠0, the two roots of P would be ±sqrt(3). They cannot both satisfy f, since at either root f/[K(K²−1)t] equals −14+6(K+1/K)t. The condition P(0)≠0 cannot be dropped here. With M=1 the constant coefficient of f vanishes as well, so f and g share the factor t, and when 6(K+1/K)sqrt(3) = ±14 they share the quadratic t(t∓sqrt(3)).

For the other cases put U=K², n=V²−2V+4, d=4V²−2V+1. The constant coefficient of the first subresultant of f and g is

    −18 K (K²−1)(M−1)(V−1)² (U d − n).

It must vanish. This is a polynomial minor identity with the indicated formal degrees 4 and 3. A common quadratic forces it even in case the leading coefficient of f vanishes, since all multiples in the Sylvester matrix are divisible by that quadratic. Neither d nor n has a unit-modulus zero, so U=n/d. The resultant divided by −4K²(K²−1)^3(M−1), after this substitution, simplifies to

    27(V−1)^3(V+1)(4V^4−2V³+9V²−2V+4)² / (n² d).

The quartic divided by V² equals 4z²−2z+1 with z=V+1/V real. It is positive. The remaining possibility V=−1 gives U=1, impossible. These polynomial computations are independently reproducible with check_two_doublets.py.

## 5. Singular phases

It remains to treat K=±1. Reversing t and b together if necessary makes K=1 with M,V unchanged. If V=M=1, J=2(x−y). After removing the factor t and clearing its denominators, x−y has numerator of degree at most one and cannot vanish identically because the poles are distinct. It cannot have both prescribed nonzero roots with multiplicities.

Suppose V=M≠1. At any root away from ±1 the regular elimination applies and gives

    f=(V−1)(t−1)^3(2t+1),       g=−(V−1)(t−1)²(t+2).

There is no common root there. The two equations for x,y are incompatible at t=−1. Thus P has a double root at t=1. The identity (1−t²)x=t(t−1) modulo P gives x(1)=−1/2 by differentiation, so h=(p−1)/2. The same holds for y with conjugate constants. Direct differentiation now gives

    F'(1) + J'(1)/2 = 3(V−1)/2.

This identity holds with p and bar(p) treated as independent quantities. It does not need bar(p) = 1/p. That relation does hold here, since a double root of P at t = 1 makes its constant and leading coefficients equal, but it is not used. The script checks both versions.

Both derivatives must be zero because the root is double. This final contradiction would exclude the seven-node case under the hypotheses above.
