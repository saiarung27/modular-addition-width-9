# A short exclusion of the core with two doublets

This replaces Sections 1 to 5 of Part IV.C. It is the argument checked in `formal/MaisO62/CoreSeven.lean`.

Let p be the pair without a doublet, so 2p and 4p carry the doublets. Use the chart of Part IV.C at the seven dense nodes t: x_l = α a_l/(t − z_l) and y_l = β b_l/(t − z_l), with real scales α and β, real poles z_{2p} and z_{4p}, and nonreal conjugate poles z_p and z_{−p}. Write L_l = t − z_l. A bar denotes complex conjugation of a constant. Since the poles of the doublet pairs are real, x_{−2p} = α ā_{2p}/L_{2p}, and similarly for 4p and for y.

**The square rows at 2p and −2p.** Both come from the label pair ±p, which has no doublet, so neither row needs a correction. With Q₁, Q₂ of degree at most two and D = L_p L_{−p} L_{2p} L_{4p},

    x_p² + 2 x_{4p} x_{−2p} + 2c x_{2p} = αβ Q₁/D,
    x_{−p}² + 2 x_{−4p} x_{2p} + 2c x_{−2p} = αβ Q₂/D.

The bias terms are 2cα a_{2p}/L_{2p} and 2cα ā_{2p}/L_{2p}. Multiply the first row by ā_{2p}, the second by a_{2p}, and subtract. The bias cancels. After clearing denominators,

    α N(t) = β L_p L_{−p} (ā_{2p} Q₁ − a_{2p} Q₂),

    N = ā_{2p} a_p² L_{2p} L_{4p} L_{−p}² − a_{2p} a_{−p}² L_{2p} L_{4p} L_p²
        + 2 (a_{4p} ā_{2p}² − ā_{4p} a_{2p}²) L_p² L_{−p}².

N has degree at most four.

**The order-three row of the second factor.** With U of degree at most two,

    2 β P(t) = α U(t),
    P = b_p b_{2p} L_{−p} L_{4p} + b_{4p} b_{−p} L_p L_{2p} + b̄_{2p} b̄_{4p} L_p L_{−p}.

**Contradiction.** Multiply the two relations and cancel αβ. The polynomial

    2 P N − U L_p L_{−p} (ā_{2p} Q₁ − a_{2p} Q₂)

has degree at most six and vanishes at the seven distinct nodes, so it is zero. At t = z_p the second term vanishes, and

    P(z_p) = b_p b_{2p} (z_p − z_{−p})(z_p − z_{4p}) ≠ 0,
    N(z_p) = ā_{2p} a_p² (z_p − z_{2p})(z_p − z_{4p})(z_p − z_{−p})² ≠ 0.

This is a contradiction. ∎

**Relation to the earlier argument.** Part IV.C used the two label differences belonging to the doublet pairs. It observed that the difference belonging to ±p has a quotient of degree at most two with zeros at both real poles, and did not use it further. That quotient has a double zero at z_{2p}, because both rows carry the same bias pole there. It therefore vanishes, and the elimination is not needed.
