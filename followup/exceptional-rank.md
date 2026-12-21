# A rank obstruction to the three exceptional columns

**Scope.** This is a proposed paper argument for the last five-ordinary-node case in [the 8+3 analysis](../handoff/eight-plus-three.md) at [the handoff commit](https://github.com/saiarung27/mais-o62-mod9/commit/2a68544bce0137f72ba6cd1127fbd8320393c5b9). It does not settle the unrestricted width-15 question. It uses the [one-sided chart](../handoff/one-sided-chart.md) and [pseudovector](../handoff/pseudovector.md), and does not use the final pencil calculation. The base rank-14 reduction is still a paper argument.

## Claim

With the handoff's notation and hypotheses, at most **two** columns of $S$ can occur at the exceptional parameter $s$. Together with the handoff's separate exclusion of at most two exceptional columns, this would rule out the 8+3 configuration, in either orientation.

## Proof

Use a unit relabeling modulo 9 to make the missing pair $\pm1$. Denote the three columns of $T$ by $T$ as before. Suppose there are three exceptional columns $U\subset S$ and set $E=T\cup U$. The left coordinates at the other two pairs, $\pm2,\pm4$, are proportional to one fixed, nonzero-on-those-pairs vector throughout $E$. This follows from the definition of $s$ and the constant ratios on $T$. The scalar of proportionality on each column can be taken real, since opposite coordinates are conjugates. Scale each preactivation by its reciprocal, scaling its bias too. This rescales the product and both square rows by the same nonzero column factors. All ranks and row memberships are preserved.

In these coordinates let $f_2,f_4$ denote the common left coefficients and $v$ the coefficient at frequency 1. On $U$ we have $v=0$. On $T$, $v=\alpha+\beta/z$ up to a fixed nonzero complex factor, $\beta\ne0$, and the three $z$ values are distinct with modulus one. Therefore $1,v,\bar v$ are linearly independent on $T$ by the ordinary Vandermonde determinant, after multiplying the rows of evaluations by $z$. The total bias on $T$ is a single real scalar $c$. The biases on $U$ need not be fixed.

### Restriction to U must be injective

Write $N_E$ for the restriction of the rescaled off-diagonal product row space to $E$. The one-sided chart gives its basis before restriction as $x_b y_j$ for $j\ne b$, with $b$ a live base label. The normalized $x_b$ is constant on $E$. Among the right rows the live coordinates vanish on $T$ and are proportional on $U$. The two remaining right rows are at $\pm1$. Consequently $\dim N_E\le3$.

On $U$ all left vectors are identical. The three product columns are part of the selected independent basis, so their three right factors must be independent. Every right coordinate row on $U$ occurs up to a nonzero factor as an off-diagonal product, since the left vector has at least two nonzero entries. Hence $\dim N_U=3$. The restriction map $N_E\to N_U$ is surjective by definition and **injective** by dimension.

### Two one-input rows violate injectivity

The left square rows at frequencies $1,-1$ lie in $N_E$ because $L=0$. At those two frequencies the only contributing quadratic pairs, besides the bias, are $(-4,-4),(2,-1),(-1,2)$ and their negatives. On $T$ the two rows take the form

$$
\binom{Q_1}{Q_{-1}}=
\binom{\bar f_4^2}{f_4^2}+
2\begin{pmatrix}c& f_2\\ \bar f_2&c\end{pmatrix}
\binom{v}{\bar v}.
$$

On $U$ just the constant vector remains, regardless of its biases. The two restrictions to $U$ thus span at most one dimension.

The matrix on $T$ is invertible. By the pseudovector lemma, replacing $v$ by one fixed complex number gives a real preactivation of constant nonzero magnitude. After one common real rescaling this is a sign vector with three positive entries, one per residue class modulo 3, up to overall sign. Neither rescaling nor changing the sign affects invertibility. In this gauge $c^2=1/9$ and

$$
|f_2|^2=\frac4{81}\left|\sum_{a\in A}\zeta^{2a}\right|^2,
\qquad \zeta=\exp(2\pi\mathrm{i}/9),
$$

where $A$ is the three-element set. Equality $c^2=|f_2|^2$ would make the squared magnitude of the sum equal to $9/4$. The squared magnitude is an algebraic integer, as a sum of roots of unity. A rational algebraic integer is an integer, which excludes $9/4$. The same calculation works for every choice of marked pair before relabeling.

Since $1,v,\bar v$ are independent on $T$, the two square rows are independent on $T$ and therefore on $E$. Their images on $U$ are dependent. This contradicts injectivity. In particular the possible fifth-degree interpolation ambiguity on the five ordinary nodes is immaterial to this argument.

## Verification boundary

Run `python3 followup/check_exceptional.py` from the repository root. It checks the frequency sums, the sign enumeration, and the determinant obstruction for every primitive label with exact integer polynomial arithmetic. It does not verify the chart lemmas or the dimension argument. The conclusion is conditional on the reductions named above.
