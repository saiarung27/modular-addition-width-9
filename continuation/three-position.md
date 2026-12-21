# Proposed exclusion of a three-position input support

This note closes Target A of [the three-factor reduction](three-factors.md) at the level of a proposed paper proof. The argument uses only the first paragraph of Target A and does not require the later star tensor equation, the sign-vector argument or an assumption of everywhere nonzero exterior labels. All ranks are complex ranks. By real form we mean fixed by conjugation together with interchange of opposite labels.

## Setup

Assume the minimum support is three. By the output support bound, after swapping inputs a pair [i] on X has exactly three positions S. On S both Y and H are pure [i] by the support count. Write T for the remaining eight positions. Choose j so that k = 2j and i = 2k modulo nine, changing signs if needed. Thus on T the left labels are ±j, ±k.

The T products make all four exterior diagonal units, since the corresponding h rows vanish on S. Adjoin those four units. They cannot split into two components since each pair requires at least five ordinary columns by the output support bound. A joint component needs at least seven by the connected-product bound. If it had exactly seven, it would be tight on the four exterior labels and excluded by the two-pair square argument of Section 5 of the base reduction. In that case each of the four exterior units lies in that component's ordinary span by the direct sum property. Thus all eight ordinary columns are in one connected component.

The left span has dimension four. The right span contains the four exterior axes and has dimension at most five by the connected-product bound. If the right [i] projection vanished on T, projecting the expansions of E_{±i} to that right plane would realize both units on S alone, contradicting output support at least five and uniqueness. So the right dimension is five. Use coordinates y_j, y_{−j}, y_k, y_{−k}, z where z is the real scalar on the remaining right line in the [i] plane. In particular these five rows are independent on T.

Let N be the span on T of the off-diagonal products on the four exterior labels and all x_l z. It is precisely the restriction of the original off-diagonal space. Its dimension is four because the eight independent products span the full four-dimensional diagonal. The four rows D_l = x_l y_l are independent modulo N. The missing label and the order-three frequency give

    x_k² in N,                  x_j x_k in N.                 (1)

Indeed at 2k the only contributing ordered pair is (k,k). At 3j the two ordered pairs are (j,k),(k,j). Neither frequency is present on the left, so neither has a bias contribution. Conjugation gives the opposite rows.

## Rectangular support lemma

Put U = supp x_k within T, W = T minus U and b = rank Y_U. The claims are

    dim(N restricted to W) = 5−b,
    {n in N vanishing on W} = span{x_k y_j, x_k y_{−j}, x_k y_{−k}, x_k z}.  (2)

This is the rectangular version of the support lemma. Here is the full dimension proof. Both e_k and e_{−k} belong to Y_U by the diagonal expansions and equal supports. The displayed span on the right has dimension b−1 and vanishes on W. For the reverse bound consider the W products together with all exterior diagonal units except E_k. Their rank is 3 + dim(N restricted to W), by projecting away the diagonal. Their left span has dimension three. Write a_s,b_s for the two factor dimensions of each of their n connected components, and e = sum a_s − 3. The connected-product bound gives

    dim(N restricted to W) ≥ e + sum b_s − n.

There is a dependence of the original connected configuration with nonzero partial sum in each of the n components. For any one of them this follows because its span intersects the span of its complement nontrivially. A finite union of proper subspaces cannot exhaust the dependence space. Denote these nonzero matrix sums by M_s. Their sum has right span in Y_U because all omitted terms do. Contracting M_s with separate left functionals gives a map into the direct sum of the right component spaces of rank at least n. Requiring the functionals to be restrictions of one common functional costs codimension e. The resulting image lies in the kernel of the sum map to the right space modulo Y_U. This latter map is onto since the component directions together with Y_U span the five right directions. Hence

    sum b_s − (5−b) ≥ n−e.

Combining proves the first claim and dimension then proves the second. This proof also works in the equal-size setting of the earlier support lemma. It needs the diagonal units in the augmented configuration and e_k in Y_U. It does not need every unit to be individually obtainable from the ordinary columns for that dimension argument.

## Comparison of two rows

By (1) and (2), after division by x_k on U, there are constants with

    x_k = A y_{−k} + B y_j + C y_{−j} + D z,
    x_j = E y_{−k} + F y_j + G y_{−j} + L z.                  (3)

Multiply the first equality by x_{−k} and compare with its conjugate multiplied by x_k. Both expressions extend to all T by zero on W. Modulo N this gives A D_{−k} = bar(A) D_k. Thus A = 0.

If W is empty, multiply the first equation by x_j. The left side lies in N by (1), so B = 0. Next multiply the conjugate of the first equation by x_j and compare with the second equation multiplied by x_{−k}. Modulo N this gives bar(C) D_j = E D_{−k}. Hence C = E = 0. This leaves x_k proportional to the real row z, impossible since x_k and x_{−k} are independent.

## Handling all zeros

Suppose W is nonempty. On U the first equality and its conjugate place the independent x_{±k} rows in the span of y_{±j},z. The dimension of this latter span on U is b−2 because Y_U contains e_{±k}. Consequently b ≥ 4. Each W product is nonzero and cannot be diagonal in the real form. The restriction in (2) therefore has rank at least one, so b = 4 and this rank is exactly one.

W cannot have a single position. Otherwise its right vector would be outside Y_U. Every added diagonal unit has right vector in Y_U as well. To see this, e_{±k} are already there. If one of e_{±j} were absent, contraction by a right functional vanishing on Y_U and nonzero on that axis would force the lone W left factor to be proportional to the single complex axis e_{±j}, impossible for a nonzero real-form column. With all four axes in Y_U the lone product would split off, contradicting connectedness.

On W the left factor is pure [j]. If any one of y_k,y_{−k},z were nonzero there, call that row v. The nonzero row x_j v would span the restricted N and would have no zeros on W since no W column is diagonal. The ratio of x_{−j} v to x_j v fixes the left direction throughout W. The rows x_j y_{−j}, x_{−j} y_j and x_j times each of the other right coordinates now fix the whole right direction as well. All W products would be proportional. This contradicts independence since there are at least two. Thus W is pure [j] on both sides.

On U the rows y_{±j},z span exactly the plane of x_{±k}. In particular z = a x_k + bar(a) x_{−k} there with a nonzero, since z is real and not identically zero. The equality extends globally as both sides vanish on W. Rewrite the second equation of (3) on U as

    x_j = E y_{−k} + P x_k + Q x_{−k}.

Multiplying by z extends this equality to all T. Products of any left row with z are in N. But z y_{−k} equals bar(a) D_{−k} modulo N. Therefore E = 0. The left span on U has dimension two. It contains e_{±k} by projection of the diagonal expansions onto the right k coordinates, since y_{±k} vanish on W. Hence every U left factor is pure [k]. Every W left factor is pure [j]. Partitioning the products and units by their left plane now splits the configuration, a contradiction.

Both possibilities for W have been excluded. This finishes the proposed three-position argument.
