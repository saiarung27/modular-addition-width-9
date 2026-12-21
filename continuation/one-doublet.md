# One pure doublet and nine dense columns

This argument supplies the normalization and conclusion for g = 1 directly. It uses the equal-support idea from the earlier notes, without the preceding support classification from those notes.

Use a unit relabeling to make the pure pair [1]. Divide each left vector by its entry at 1, each right vector by its own entry at 1, and all product and square rows by their product. Both normalized base rows are 1. Write x,y for the normalized factors in this proof only. The square equations have the form r times the left quadratic sum plus a multiple of the left coordinate, or 1/r times the right quadratic sum plus a multiple of the right coordinate. Here r is the ratio of the two original entries at 1. We need only that it is nonzero.

The five nonbase x rows and the five nonbase y rows are each a basis of the normalized off-diagonal space N by the factor ranks. Write the x rows in the y basis. For distinct nonbase labels a,b, expanding x_a x_b in the two ways modulo N leaves only the corresponding two diagonal terms. Their independence forces both off-diagonal entries of the basis change to be zero. Thus x_l is proportional to y_l for each label. In particular the squares y_l² are independent modulo N. The product y_a y_b of distinct nonbase rows lies in their two-row span. Indeed, expand in the five basis elements and multiply by a third row y_d. Comparing (y_a y_b)y_d with y_a(y_b y_d) modulo N kills the coefficient of y_d by square independence.

Put s=y_{−1}. The four partial rows at ±2,±4 vanish on the two pure positions. For one such row v, the two-term relation for sv has no s term by evaluation at those positions. Thus s is a fixed nonzero constant on the nine core positions. The partial rows are independent on the core. No linear combination of them is the constant 1 there. Otherwise multiplying that equality by each partial row and extending by zero gives a relation modulo N forcing each coefficient to vanish. In particular each two-term relation between partial rows uses both coefficients, since they never vanish on the core and none is constant.

Taking reciprocals gives four nonconstant affine functions of a single parameter t on the core. Thus each partial left and right row has the form a_l/(t−p_l), b_l/(t−p_l) with a common pole per label and the four poles distinct. The two global rows on either side are constant on the core. The nine nodes are distinct, since equal parameters would give proportional products. Write D for the product of the four pole factors. Every N row on the core has form μ + Q/D with degree Q at most three. For a row zero on the pure doublet, μ = 0.

The original biases vanish on the doublet. Indeed the off-diagonal restriction has rank one because only s survives normalization. The original square at frequency 1 is just twice the bias times the left coordinate there. Thus the real biases are proportional to the conjugate of the right coordinate. Its two real directions differ since a fixed off-diagonal phase and coincident directions would give proportional products. This forces both biases to vanish.

Write f,g for the normalized left and right rows on the core. The order-three equation gives rB=A with A,B polynomials of degree at most three and B = D times the sum of f_u f_v over ordered primitive pairs u+v=3. The pairs up to order are (1,2), (−1,4), (−2,−4). Thus B is nonzero at every pole, since exactly one unordered term survives there. In particular A and B are nonzero. These relations hold on all nine nodes with no cancellation.

For k=1,−1, the right square rows vanish on the pure columns and hence have the form Q_k/D on the core. Put

    U_k = D² (sum_{u+v=k} g_u g_v) / g_k,    V_k = D Q_k / g_k.

These are polynomials of degree at most seven because g_k is a nonzero constant, and each term of the quadratic sum uses at least one partial label. The bias part after division by g_k is independent of k. Therefore

    B (U_1 − U_{−1}) − A (V_1 − V_{−1})

vanishes at all nine nodes. It has degree at most ten. The quotient by the node polynomial has degree at most one and vanishes at both poles for ±2, where no squared label can double to ±1. Hence the quotient vanishes identically. Yet at either pole for ±4 the numerator has exactly one nonzero double-pole contribution after multiplication by D², multiplied by a nonzero B value. This contradiction excludes g = 1.
