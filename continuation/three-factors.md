# Three factors and minimum support in the eleven-product problem

Private working proof, December 21, 2026. This is a proposed reduction for independent review. It does not decide width 15. It uses the primitive rank-11 case of the earlier reduction. The new steps below need a mathematical audit. The finite check only tests the small integer counts.

## 1. Hypotheses and a symmetric tensor

Write I = {±1, ±2, ±4} modulo 9. A pair means a conjugate pair [i] = {i,−i}. For t = 1,…,11 let X_t and Y_t be nonzero vectors with conjugate entries at opposite labels. Rows are denoted by x_i, y_i. The eleven products X_t ⊗ Y_t are independent. Their span contains all six diagonal units E_i. The configuration of the eleven products and six units is connected in the vector matroid. Let N be the span of off-diagonal rows x_i y_j with i ≠ j. Its dimension is five. Row products are componentwise.

For each nonzero frequency a the following two rows belong to N, with the same real bias row c in both formulas and x_a = y_a = 0 outside I.

The eleven columns are a chosen basis of the products in the primitive block, taken from the rank-14 case of the reduction. The fifteenth neuron may have zero product, or a further nonzero product in the span of this basis. It can be discarded. Each E_i has a unique expansion in the chosen basis, and since L = 0 every combination of neurons whose product part is diagonal has zero one-input part. This applies to that expansion, which is all that the two displayed memberships use.

    Q^X_a = sum_{r+s=a in Z/9, r,s in I} x_r x_s + 2c x_a
    Q^Y_a = sum_{r+s=a in Z/9, r,s in I} y_r y_s + 2c y_a

Let h_i be the unique coefficients expressing E_i in the eleven products and H_t the vector with coordinates h_i(t). These rows have conjugate symmetry. The following identity is over C, with no conjugation in tensor contractions.

    sum_t X_t ⊗ Y_t ⊗ H_t = sum_{i in I} e_i ⊗ e_i ⊗ e_i.        (1)

The H columns are nonzero by connectedness. Also N is the annihilator of the six h rows under the bilinear dot product. Only X and Y have square constraints. The symmetry below concerns the multilinear identity.

### Lemma A. Every choice of two factors gives an independent list of eleven products and a connected configuration on adjoining the six units.

Regard (1) as a zero sum of seventeen tensors with minus signs on the six added terms. It has no nonempty proper vanishing subsum. Otherwise all six independent relations on the XY configuration obtained by slicing the last factor would split across that partition. They span its entire relation space by the rank 11 count. Stability of the relation space under that coordinate restriction says the spans of the two parts intersect trivially, violating connectedness.

If any other two-factor configuration split, projecting the vanishing tensor sum onto one direct summand would give such a subsum. Thus that configuration is connected. Its factor ranks are six, so the connected-product bound of Lovitz and Petrov gives rank at least 11. Contraction against the third factor puts the six units in the span of the eleven ordinary columns. This gives the opposite bound and independence.

### Lemma B. Exact support count

Take the factors in any order P,Q,R and any label i. Put S = supp p_i, T its complement among the eleven columns. Define

    d_Q = 6 − rank Q_S,       d_R = 6 − rank R_S.

The claim is

    |T| = d_Q + d_R,         |S| = rank Q_S + rank R_S − 1.       (2)

Here and below a subscript on a factor matrix specifies columns. Both spans on S contain e_i and e_{−i} by (1). By the support lemma of the base reduction, the off-diagonal row space for PQ restricted to T has dimension d_Q. Thus combinations of the |T| independent PQ columns giving diagonal matrices have dimension |T|−d_Q. These are exactly the combinations of the six r rows vanishing on S. Their dimension is d_R. This proves (2). In particular every S has size at least three.

For use below let D_R be the subspace of coefficient vectors v with v^T R_S = 0. It lies on the four exterior labels J = I minus [i]. The ordinary PQ columns on T together with E_l for l in J have rank 4 + d_Q, and their relation space is D_R via the coefficients on the four units, up to sign. Indeed the T columns are independent and the only diagonals they can produce have zero [i] part.

Call an exterior pair active if either of its labels occurs with nonzero coefficient in D_R. The two units for an active pair belong to the same connected component of this smaller configuration. Here is a detail that matters when only a line of diagonal combinations is available. Conjugation permutes the two units and fixes each ordinary column in the real form. A component containing an active unit must contain an ordinary column, since the units alone are independent. Thus its conjugate is the same component.

If a component has n active pairs, its rank is at least 4n−1. If an active pair forms a component on its own with a one-dimensional diagonal subspace, at least two ordinary columns are needed there. A real nonzero diagonal on that pair has matrix rank two. If the whole pair of units can be made, at least three real ordinary columns are needed, since no real nonzero rank-one matrix is in the complex diagonal plane on that pair. When the two exterior pairs are in different components the diagonal subspace splits over the pairs. An inactive unit is an isolated element. An ordinary column outside the active components is also isolated, by independence.

## 2. A lower bound on output supports

Every h_i has support at least five. Suppose its support S has at most four positions. By (2) one input span on S has dimension two and the other has dimension at most three. Take X pure [i] on S by swapping inputs if necessary. The XY products on S make both E_i and E_{−i}, so the off-diagonal row rank there is at most |S|−2. The rows x_i y_l with l ≠ i have exactly this dimension, since x_i never vanishes and Y_S contains e_i. They span that restriction. The square at 2i on S is x_i². Dividing by x_i shows that x_i is a linear combination of the y_l for l ≠ i. Multiply by x_{−i} and compare with its conjugate. Independence of the two diagonal rows modulo the restricted off-diagonal space forces the coefficient of y_{−i} to be zero. Hence x_i and its conjugate lie in the exterior Y rows, of rank at most one. Their independence gives a contradiction.

## 3. The minimum cannot be four

Let m be the least support size among the nine pairs in the three factors. Suppose m = 4. By Section 2 choose p_i = x_i attaining four after a possible swap. One of the other two factors must be pure [i] on S by (2). Call it R.

The seven PQ products on T span the four exterior units. A split between the two pairs would leave at most three ordinary columns in one of the pair components. Both rows of R for that pair would be supported there by uniqueness in Lemma A and purity on S. This violates m = 4. If both pairs are in one component it has rank at least seven. Hence it uses every T column, is tight and both factors on T are supported on the exterior labels. In particular Q_i is supported on S. If R = Y, then Q = H, contrary to Section 2. If R = H, the seven XY columns on T form a tight two-primitive-pair component. The zero-slack two-pair argument in the base reduction applies directly since both square rows restrict to off-diagonal rows there. This is impossible.

## 4. The minimum cannot be five

Suppose m = 5. For any support S of size five, d_Q + d_R = 6. Neither deficit can be four, since the other two factors on T would then make all four exterior units with six products. A single component would require seven, while a split would force a support of at most three in the pure factor.

Thus d_Q = d_R = 3. In the PQ configuration on T and J both exterior pairs are active. If they split, one has a full two-dimensional diagonal space. Its rows in R are supported on that component, which has at most four ordinary columns since the other active component needs at least two. This violates m = 5. The joint component costs at least seven, exactly the available rank 4 + 3. All six ordinary columns are in it and P,Q on T are confined to J. Applying the argument with Q and R exchanged shows that all three factors vanish at [i] on T. Hence all three [i] supports coincide with S.

Now use P = X, Q = Y, R = H. Write [k] for the predecessor of [i] under doubling and [j] for its successor. Choose signs so 2k = i. On S the H span consists of the [i] plane and one exterior line. If this line has a nonzero [j] projection, then D_H projects onto the whole [k] plane. The next paragraph rules this out.

On T we have a connected rank-seven configuration of six products and four exterior units. Its diagonal combinations form the three-dimensional space D_H. The base support lemma applies inside this configuration even though the six products need not make all four individual units. For clarity, its proof needs e_k in the right span where x_k is present, which follows by contracting any achievable diagonal with nonzero k entry. The configuration includes all four units, is connected and has the extremal rank. These are the other inputs to the support proof. The restriction of the X square at i is just x_k², and the analogous fact holds for Y. By the support lemma x_k on its support is a combination of y_l with l ≠ k. Multiplication by x_{−k} and comparison with the conjugate removes the y_{−k} term because the two k diagonal classes are independent modulo the off-diagonal space, by the surjective projection of D_H. Thus x_{±k} lie in the span of y_{±j} there. These two left rows are independent on T for the following reason. The H rows for J on S have rank one, so D_H is the hyperplane of vectors annihilated by one nonzero vector u. The space D_H is stable under the conjugation exchanging opposite labels, so u has entries of equal modulus at opposite labels and is not a multiple of a coordinate vector. Hence D_H lies in no coordinate hyperplane, and some achievable diagonal has all four exterior entries nonzero. It is a combination of the products on T, whose factors are confined to J there. Thus X_T and Y_T both have rank four. The right span on that support contains e_{±k}. Its dimension must therefore be four. The support lemma forces every off-diagonal product to vanish on the complement, which no nonzero real product can do. The support is all T. Reversing inputs gives the analogous expressions for y_{±k}. Multiplication now puts the two k diagonal rows in the span of the two j diagonal rows modulo the off-diagonals. The entire diagonal quotient would have dimension at most two, against dim D_H = 3.

The H exterior line on S must therefore be supported solely at the predecessor [k]. In particular h_j is supported on T. Its size is five or six. It cannot be six, since X_T and Y_T have rank four each as shown above, so (2) would give size seven. It is five. Apply the just-proved size-five statement to this support for [j]. Its H exterior line must be supported solely at the predecessor of [j], namely [i]. But H has no [i] entry anywhere in T. This is the contradiction.

## 5. If the minimum is at least six, all omissions are common pure doublets

Now |T| ≤ 5. No pair of supports can be disjoint. In particular D_R cannot contain a whole coordinate plane, since that pair of R rows would vanish on S. The same holds for D_Q.

If d_R ≥ 2, both exterior pairs must be active. If connected together they cost at least seven, so d_Q ≥ 3. If split, d_R = 2 with a line on each pair, and d_Q ≥ 2 since the rank cost is at least six. The same argument with factors exchanged shows that neither deficit can be three or more. Indeed a deficit of three forces a joint component and the other deficit at least three, exceeding |T| ≤ 5.

For nonempty T both deficits are positive. This follows either from the support lemma in both orders or from the impossibility of a nonzero purely diagonal real product. The only options are (1,1) and (2,2).

* For (1,1), the two ordinary columns produce a nonzero real diagonal combination. It has only one active pair by matrix rank. The two factors on those two columns must span exactly its plane. Applying the same argument to the other ordering makes all three factors pure in the same pair.
* For (2,2), there are four columns. Both exterior pairs are active and must split. Each has two ordinary columns. The same rank argument gives one pure doublet per pair, again aligned in all three factors.

Each pure column omits both other pairs. Each omitted label forces the whole column to be pure in all three factors. For any fixed pure pair there are exactly two such columns if any occur, by counting them in the omission set of either other pair. All remaining columns have all labels in X,Y,H.

Thus the number g of distinct pure doublets is 0, 1, 2 or 3. The core has 11−2g dense columns. The cases g = 0 and g = 3 are the dense and six-pure arguments in the earlier reduction. The case g = 1 is the equal-partial-support case with one global pair. Its hypotheses can be obtained directly by normalizing at the pure pair and applying the diagonal change of basis, or from the grouped argument below. The case g = 2 is addressed by the separate proposed argument in two-doublets.md.

## 6. Exact remaining targets if the preceding arguments survive review

### Target A. One input support has size three

Write X for that input, let [i] be the pair, S the three positions and T the other eight. Both Y and H are pure [i] on S by (2). On T the XY products make all four exterior units. They and the four units are connected. A split between the pairs would require at least ten ordinary columns, since the two relevant exterior h pairs each have support at least five and must vanish outside their own components. A joint component needs at least seven columns. If there were only seven and one isolated product, those seven would be tight and make all four units. The two-pair square argument in the base reduction would exclude that component. Thus all eight products belong to one component. The right span on T contains both exterior planes and has dimension at most five by the connected-product bound. The right [i] projection cannot vanish completely. Otherwise projecting the expansions of E_{±i} onto the right [i] plane would make them from the three S columns alone, contradicting the output support bound. Hence that projection is a real line.

On S, the three YH products are independent by Lemma A. They span the [i] diagonal plane and one off-diagonal direction. The two Y directions and the two H directions have full plane rank. For each exterior label l, the sum of x_l(t) Y_t ⊗ H_t on S is a matrix whose first factor space lies in the fixed Y line coming from T, by projecting (1) onto the [i] plane in Y. In the span of the three YH products there is at most one dimension of matrices with that first factor. Indeed a nonzero diagonal cannot have that fixed real first direction, and the quotient by diagonals has dimension one. Some such sum is nonzero, since otherwise all exterior X entries vanish on S by independence, splitting the original configuration. Consequently on S the exterior X components have the form u times one real row g, with fixed nonzero real-form u in the exterior four-space. The nonzero matrix has rank one and selects a real H line too. Every functional on H at [i] killing this line has zero XY contraction on T, by (1) and projection onto the exterior X coordinates. The XY columns on T are independent. Hence the H projection at [i] on T is exactly that line. It is nonzero by the same nonzero matrix.

The H line must occur on at least two positions of T since the h_i support has size at least five. A real linear functional on H at [i] killing that line gives a nonzero diagonal combination supported only on S. Therefore the restricted off-diagonal rank on S is at most two.

Choose bases for the two lines. After absorbing a nonzero scalar into u, on T the tensor equation becomes

    sum_{t in T} X_t ⊗ Y_t ⊗ H_t
      = sum_{l in J} e_l ⊗ e_l ⊗ e_l + u ⊗ e_* ⊗ e_* .           (3)

The dimensions are 4, 5 and 5. A star denotes the fixed real direction in its own factor. On S, g has either one or three nonzero positions. Indeed a sum of two of the three YH products with nonzero coefficients has rank two because any two Y directions and any two H directions are distinct. The latter follows from the common off-diagonal phase on S and independence of the three YH products.

The square constraints must hold with the same biases across both sides and with the signs and scales of the three removed columns restored. Do not assume u has both exterior pairs, g is everywhere nonzero, or all exterior X entries on T are present. The old 8+3 argument needs two everywhere-present input pairs. In (3), choosing the signs of the star bases can change the sign of the displayed u relative to the vector on S.

### Target B. Two doublets and a seven-column dense core

Let [a],[b] be the two pure pairs and [d] the third. The omission of [d] consists exactly of the two doublets. The two lines of diagonal combinations from Section 5 say that on the seven core columns the projections of each of X,Y,H onto each of [a],[b] have real rank one. Collapse these two pairs to one real coordinate each and retain d,−d separately.

On each doublet the off-diagonal rank is one. The subspace N_0 of N vanishing on both doublets has dimension three, since their two nonzero off-diagonal rows restrict separately. The four grouped diagonal products are independent modulo N_0 on the core. For each pure pair choose a combination of its two diagonal rows and a within-pair off-diagonal row vanishing on its two pure positions. It has nonzero diagonal part, and restricts to a scalar multiple of the grouped square product on the core. Independence follows from that of the original diagonal rows modulo N. Every grouped off-diagonal product is in N_0.

Apply the dense reciprocal parametrization to these four grouped labels. Use a real projective parameter t, four poles (two real and one conjugate pair) and seven distinct real nodes. The original entries on the core have the form x_l = α f_l, y_l = β g_l with f_l = a_l/(t−z_l), g_l = b_l/(t−z_l), conjugate residues on opposite labels and identical real poles on each doublet pair. Here α and β are nonzero real scales varying with the node. N_0 divided by αβ consists of quadratics over D, the product of the four distinct pole factors. The two real poles follow from conjugation preserving the real grouped coordinates. To choose real t, use the ratio for the nonreal conjugate pair, which lies on the unit circle at the nodes.

The bias vanishes on the doublets. On each doublet, x_l² is proportional to x_l y_{−l}, as is forced by the square at frequency 2l. The row c x_l has the same proportionality property at l, forcing c = 0 by distinct right directions and real biases. Subtracting the matching multiple of the off-diagonal row from the square equation gives a correction C_l/(t−z_l)² for a doubled pure label. As in the six-pure argument C_l/a_l² is nonreal, or the diagonal rows for that pair have a common phase everywhere. For the other two labels put C_l = 0. Write r = α/β, δ = 2c/β on the seven samples. Then

    r sum_{v+w=2l} f_v f_w + δ f_{2l} − C_l/(t−z_l)² = Q_l/D,
    r sum_{v+w=3} f_v f_w = Q_3/D,                           (4)

where all Q have degree at most two. The right equations use g in place of f, 1/r, δ/r and their own corrections. The corrections on the two sides come from the same pure columns. Opposite labels have conjugate coefficients. The order-three polynomial D times the sum is nonzero since evaluation at a nonreal pole has one surviving nonzero term, up to the symmetry of ordered pairs.

A possible next step is to take A = Q_3 and B = D times the order-three sum, keeping the equation rB=A without canceling common sample zeros. Eliminate δ by differences after division by f_{2l}. Multiplying by D² and B gives degree at most nine. Division by the seven-node polynomial leaves a quadratic. Compare its values at the four poles, remembering that each real pole belongs to two labels. A zero of A at a real pole need not kill the correction there. This is a proposed route only.
