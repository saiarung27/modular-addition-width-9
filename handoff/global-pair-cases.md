# MAIS-O62: the remaining cases with a global primitive pair

Dec 21, 2026. This note assumes the earlier reduction to equal or strictly nested supports; see the scope and hypotheses below. This eliminates the equal-support and strictly nested layouts in the tight rank-11 primitive component, conditional on the earlier rank-14 reduction in the [pinned draft](https://github.com/saiarung27/mais-o62-mod9/blob/28eca1a42a6c2e71cc5e4af31ba996115f3e9a8d/reduction.md). It does not settle width 15.

Use the same normalization: \(b\) is in the global pair, \(I=\{\pm1,\pm2,\pm4\}\), \(X_b=z_b=1\), \(X_i=d_i z_i\), \(r=x_b/y_b\), and \(N'=\operatorname{span}(z_i:i\ne b)\) after normalization. Distinct nonbase products satisfy \(z_i z_j\in\operatorname{span}(z_i,z_j)\). The eleven columns are independent. Opposite indices are paired by complex conjugation before normalization. For a frequency \(k\), the normalized left one-input coefficient is \(r\sum_{i+j=k}X_i X_j+e X_k\), with \(e=2c/y_b\). The right coefficient uses \(1/r,z_i\), and its own bias scalar. Both belong to \(N'\). All sums are modulo 9.

The preceding sparse-case note left two layouts when only one pair is global: equal partial supports (nine columns with both, two with neither), or strict nesting (five with both, four with just the larger pair, two with neither). Call the two columns with neither partial pair the pure columns. On them \(N'\) restricts to the line spanned by \(s=z_{-b}\), and the two values of \(s\) are distinct and opposite, as proved in that note. On the union of the partial supports, \(s\) is a common constant by the two-term product relation and the overlap.

## 1. Strictly nested supports are impossible

On the four columns with only the larger partial pair \([a]\), set \(t=z_a\), \(u=z_{-a}\). Here \(s\) is constant, and every other nonzero normalized coordinate is also constant except these two (and their fixed multiples on the left). In particular the four \(t\) values are distinct because \(u=s\bar t\) and equal values of \(t\) would give identical normalized product columns. The distinct-product relation gives \(tu=A t+B u\), with \(A,B\ne0\): otherwise one of the two rows would be constant, contradicting the four distinct values. Hence \(u=A t/(t-B)\), and no sample is at \(B\).

The frequency \(3\) and its negative each receive just one cross term between the two present pairs \([b]\) and \([a]\). Of those two terms one uses \(t\), the other \(u\), times nonzero constant coefficients. This follows by enumerating the sums of the two present pairs; neither pair can double to frequency 3. There is no bias term at either frequency, because the centered factors have no frequency 3. These two one-input coefficient rows vanish on the two pure columns. Their \(z_{-b}\) coefficient in the \(N'\) basis must therefore vanish (other basis rows are zero there). Restricting to the four columns consequently gives
\[
rt,\quad ru\ \in\operatorname{span}(t,u).
\]
This forces \(r\) constant there: after division by \(t\), write \(\xi=1/(t-B)\). Both \(r\) and \(r\xi\) belong to \(\operatorname{span}(1,\xi)\); at four distinct \(\xi\) values a polynomial of degree two cannot vanish unless identically zero. Thus the coefficient of \(\xi\) in \(r\) is zero.

Now consider frequency \(2a\) and its negative. With the two present pairs, each isolates the corresponding partial square in the quadratic sum. The one-input rows vanish on the pure columns: the quadratic global square at a pure column goes to \(\pm 2b\), which is not \(\pm 2a\). If \([2a]=[b]\), also the original bias scalar vanishes on both pure columns, as follows: the rows at \(\pm b\) on those columns are \(e\) and \(e d_{-b}s\), with no quadratic terms. Both must belong to the line spanned by \(s\). Since the pure values of \(s\) are nonzero and opposite, \(e\) must vanish at both. The same statement holds on the right.

If \([2a]\) is the missing pair on the four columns, there is no bias term there, so \(t^2\in\operatorname{span}(t,u)\). If \([2a]=[b]\), the two bias coefficients there are nonzero constants, so taking a difference that cancels the bias gives \(t^2-Ku^2\in\operatorname{span}(t,u)\) for \(K\ne0\). The first case is the same formula with \(K=0\). Substitute \(u=A t/(t-B)\), divide by \(t\ne0\), and clear \((t-B)^2\). The resulting monic cubic
\[
t\big((t-B)^2-KA^2\big)-C(t-B)^2-E(t-B)
\]
would vanish at four distinct samples, impossible.

## 2. Equal partial supports are impossible

Call the nine columns with both partial pairs the core. There the two rows of the global pair are constant in each factor. All four nonbase partial rows are nonzero on the core and independent there: they are part of the \(N'\) basis and zero off the core. None is constant on the core, since the constant row on the core is independent of these four. To see this independence, if a combination of the four were a nonzero constant on the core, multiply it on the core by any partial row. Extend by zero off the core. Modulo \(N'\) the corresponding square would force that row's coefficient in the combination to vanish. This applies to all four. Then a constant on the nonempty core cannot be their combination.

The two-term relations among partial rows thus have both coefficients nonzero. On the core, reciprocals of the four partial rows are nonconstant affine forms in a parameter \(t\) chosen as any one of the reciprocals. They have four distinct finite roots \(p_i\) (coincident roots would give proportional rows). Their normalized left and right entries have the form
\[
f_i=a_i/(t-p_i),\qquad g_i=b_i/(t-p_i)
\]
with nonzero constants, while \(f_i,g_i\) for the global labels are fixed nonzero constants. The nine nodes are distinct by independence of the normalized product columns. No node is a pole. Put \(H(t)=\prod_{\text{partial }i}(t-p_i)\).

Rows in \(N'\) restrict to \(\mu+Q/H\) on the core, \(\deg Q\le3\). A row vanishing at the pure columns has \(\mu=0\), because only \(z_{-b}\) survives there. Consider the left normalized frequency-\(3\) equation. By scaling/renaming the labels we may take \(b=1\) and use the corresponding oriented frequency \(3\). Its quadratic terms pair up all six labels into disjoint pairs: \((1,2),(-1,4),(-2,-4)\). There is no bias at frequency 3 and the equation vanishes on the pure columns. Thus \(r B=A\) on the core, where \(B=H\sum_{i+j=3}f_i f_j\), and \(A,B\) have degree at most three. Each partial label occurs in exactly one term with nonzero other factor at its pole. In particular \(B\) is nonzero, and \(A\ne0\) because \(r\ne0\) and a nonzero cubic cannot vanish at nine samples. The corresponding right-side identity \(A/r=B\) holds on all nine nodes, including common sample zeros.

For each primitive index \(k\), set \(D_k^x=H^2(\sum f_i f_j)/f_k\) with sum over \(i+j=k\), and define \(D_k^y\) similarly. These are polynomials of degree at most nine. Divide the left one-input equation by \(f_k\) and multiply by \(H^2\). Its right-hand polynomial \(E_k^x=H^2(\mu_k+Q_k/H)/f_k\) has degree at most nine; the bias term on the left is now independent of \(k\). For \(k=\pm b\), the degree bounds sharpen to seven for both \(D_k^x,E_k^x\): \(f_k\) is constant, the quadratic part has no global-global term, and \(\mu_k=0\) by vanishing of the bias on the pure columns (proved in §1). Exactly the same bounds hold on the right.

Consequently the difference
\[
A(D_b^x-D_{-b}^x)-B(E_b^x-E_{-b}^x)
\]
vanishes at the nine core nodes and has degree at most ten. Its quotient by their monic node polynomial has degree at most one. At the four poles, this quotient can be nonzero only at the two labels that double to \(b,-b\). Indeed \(H^2\) leaves only a double pole of a square, \(E_k^x\) vanishes at all poles, and a double pole at \(p_i\) survives precisely for \(k=2i\); the surviving value is nonzero before multiplying by \(A\). The quotient has two other distinct zeros, so vanishes identically. Thus \(A\) vanishes at the two predecessor poles. On the right the same argument forces \(B\) to vanish at those poles. Divide both by their two common pole factors. This preserves \(rB=A\) on the nodes and leaves nonzero polynomials of degree at most one.

For an arbitrary label \(k\) repeat the left difference argument with reference label \(2b\). Its quotient still has degree at most one: the numerator has degree at most ten and nine roots. The reference \(2b\) has no variable predecessor, so the quotient now vanishes at every pole except possibly \(p_i\) for \(2i=k\). With at least three zeros it is identically zero, forcing the new \(A\) to vanish at every partial pole as \(k\) varies. A nonzero polynomial of degree at most one cannot do that.

## Outcome

Together with the sparse-case note, these arguments exclude rank-14 configurations with one or two global primitive pairs. The dense layout with three global pairs is addressed by §8 of the draft and still merits full audit. The no-global-pair layouts, beyond the special case addressed by §9, remain the substantive open branch. The global-reference normalization used here cannot be applied to them without a replacement argument.
