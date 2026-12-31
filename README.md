# Generic Fibers of the Four-Moment Map for Gaussian Mixtures

[中文](README.zh.md) · [Paper](manuscript/paper.pdf) · [Lean statements](lean/Main.lean) · [Formal scope](lean/README.md) · [Reproduce](REPRODUCE.md)

How many mixtures could explain the same measurements? In seven variables, a nine-component Gaussian mixture has 323 free parameters. Even if we know all 329 nonconstant joint moments through degree four exactly, **a general complex observation has two explanations**. The weights and means agree. A reflection changes the covariances.

[Ganz](https://hexagonmath.org/2612.05048v1) found the reflection and proved that the finite count is even. [Graham](https://hexagonmath.org/2612.00437v1) obtained dimension and rank results. We show why no third explanation, including a special one, can fit general data in this example. The same result holds for **n + 2 components in every dimension n ≥ 7**.

## What the theorem counts

Fix the number of components k. We work over the complex numbers with nonzero weights summing to one and arbitrary symmetric covariances, one per component. Observations are exact raw joint moments of total degree at most four. We count distinct lists modulo simultaneous permutation on a nonempty Zariski open of the image.

| Number of components | Presentations for a general observation |
|---|---|
| 1 through n + 1 | One |
| n + 2 | Two |
| n + 3 through b(n) | Infinitely many, all related by one group action |

For 7 ≤ n ≤ 15 the upper bound b(n) is A(n) = ⌊(n+3)(n+4)/12⌋. For n ≥ 16 write n = 10t + s with 4 ≤ s ≤ 13. Put a = max(s−2, 2s−8) and let c be 2s−1 for s ≤ 7 and 2s−2 otherwise. Then **b(n) = 9t² + (3+c)t + a − 1**. This covers every k through A(n) for n ≥ 49 and at least through n + 10 in the intervening dimensions. Some cases at or below A(n) for 16 ≤ n ≤ 48 remain outside the result.

After matching the distinct means, let W be the diagonal weight matrix and let L have rows (1, μᵢᵀ). The conditional second moments are the quadrics gᵢ(x) = (μᵢᵀx)² + xᵀΣᵢx. The whole fiber is obtained by keeping weights and means and replacing g by Cg, where CᵀWC = W and CL = L. Each C produces a different list. No shorter presentation exists. For n ≥ 16 the proof only needs orders two, three and four.

## Why a reflection is the whole ambiguity at n + 2

The fourth moment mixes squares of quadrics with fourth powers of linear forms. A tangent-space test finds the span of the quadrics. Two perturbations with matching first derivatives then determine their weighted Gram tensor. Subtracting the recovered part exposes the fourth powers. The remaining ambiguity acts on a line at n + 2, leaving just the two signs.

A [rational example](checks/example.py) checks all 329 equalities for two real mixtures with positive definite covariances. Their fifth moments along the first coordinate differ by 2900/121. This is a limit on what a method using only four moments can distinguish. The theorem gives no guarantees for noisy estimates, no efficient reconstruction algorithm and no universal count of positive real solutions.

## Status and reuse

This AI-led research preprint has not been peer reviewed. The paper gives the mathematical argument, including exact rank tests. Lean checks conditional results and key reductions. The numerical certificates and external geometric inputs are described separately in the formal scope guide. No priority claim is made.

Original code and Lean sources use the [MIT license](LICENSE). Original text, paper and tables use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [credits and exceptions](NOTICE.md).
