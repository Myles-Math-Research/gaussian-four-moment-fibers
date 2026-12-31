# What the Lean files check

The entry points in [Main.lean](Main.lean) are `GFM.two_solutions` and `GFM.four_moments`. Both are conditional. They take explicit hypotheses in [Inputs.lean](Inputs.lean). Read the conclusions in [Problem.lean](Problem.lean) and [Target.lean](Target.lean) before inspecting the proof. The [reproduction instructions](../REPRODUCE.md) give the toolchain and replay commands.

## Interpreting the statements

Take K to be the complex numbers and X to be the vectors of length n over K. The algebraic lemmas generally use an arbitrary characteristic-zero field. The parameter index is Fin k. The main statements use the coordinate predicates `LinN` and `QuadN`. No order on K, common covariance or extra projection is imposed. Each legal weight is nonzero and the sum is one.

* `FiberClaim` is an equivalence for **every** legal competitor. `Orbit` includes a permutation, matched weights and means, preservation of the bilinear form, the constant and mean columns, and the change of second moments.
* `TwoClaim` exhibits a legal second list, distinct after quotienting by permutation, and proves that every legal list in the fiber is equivalent to one of the two. The cardinality in `TwoSolutions` is fixed to n + 2.
* `OnImage` requires a polynomial test nonzero at some attained observation. At every attained observation passing that test there exists a good representative for the whole fiber. The paper also explains how to shrink to an open of the closure contained in the image. The algebra works with evaluations on all directions. Dual monomial coordinates on the finite-dimensional spaces of forms are linear combinations of evaluations by interpolation.
* The main orbit target uses observations of orders one through four. In the top-quartic argument `GFM.recovery` needs only orders two through four given the contact and rank assumptions.

## Proof map

| Mathematical step | Source and checked result |
|---|---|
| Covariance representation | [Model](Model.lean) and [Coordinates](Coordinates.lean) give `acceptedConversion`, both existence and injectivity for symmetric covariances, and closure of the spaces of forms. [Lower](Lower.lean) expands raw directional moments. |
| Mixed quartic | [Jet](Jet.lean) checks polynomial tests on perturbed lists, including the second-order cancellation. [Pair](Pair.lean) proves the square linear system and polarization arguments. [Recovery](Recovery.lean) derives `recover_gram` from contact and a transverse square. |
| Homogeneous top part | [Rank](Rank.lean) proves the augmented ideal test using the last skew row. [Lower](Lower.lean) controls Waring scales and both fixed columns and proves the converse. |
| Finite tests | [Certificates](Certificates.lean) proves that a full residue minor and the indicated independent relations exhaust the kernel. [Blocks](Blocks.lean) assembles such systems in triangular order. [Range](Range.lean) checks the size estimates, including the threshold 49 and the strict subgeneric inequality. |
| Cone | [Homogeneous](Homogeneous.lean) checks the encoding, monic scales and recovery. [Certificates](Certificates.lean) checks the skew relation when constant and mean columns are killed. [Chart](Chart.lean) transfers minors and normalized normals and proves contact and transversality. [Padding](Padding.lean) checks translation of equations and intersection of the two spans. |
| Exhaustion | [Line](Line.lean) constructs the reflection and proves exhaustiveness and distinction given a nondegenerate normal line, independent quadrics and distinct means. [Certificates](Certificates.lean) also checks freeness and exclusion of duplicate means. [Main](Main.lean) combines source opens and transfers to observations. |

## External inputs and the limits of the checks

1. `Geometry` uses irreducibility and the dense-open consequence of Chevalley's theorem. `General` requires a nonempty principal open on the source. The concrete existence of those opens and the hypotheses below are paper inputs. Generic smoothness is used on a good source list only.
2. `Inputs` offers two routes. `Top` asks for the augmented rank conditions and the inclusion of the Zariski tangent in the displayed differential space. `Completed` asks for two independent completions with the stated pivot evidence on the lifted cone. At the maximum size one appends empty lists. The pure-power hypothesis in each case is supplied by the cited subgeneric Waring theorem, including the scale and rank arguments of Section 2.1.
3. `GFM.Block.accepted` is the algebraic assembly rule. Take one patch per exact support, level d minus support size in degree d, and use only pivot rows. Every off-diagonal contribution is from a larger support and kills the pure product relations. The specialization to the concrete monomials, independence and counting of skew matrices, deletion of entries and passage to generic rank are justified in the paper. The code computes the finite ranks outside Lean.
4. For `GFM.Chart.acceptedSample` use the integer polynomial coefficient ring and its maps to its fraction field and to the residue field at a sample. `Chart.specialization` compares fractions with denominators nonzero at the sample. The pivot block uses the transpose of the program's pivot minor. A normalized normal reads one free coordinate after subtracting the pivot prediction. The chosen stack minor gives the complementary quadratic monomials. `Chart.of_sample` supplies the evidence used in `Minor`. The concrete coordinate maps, samples, rank upper bound and transfer from generic coefficients to general complex points remain external.
5. `FrameInputs` adds independence, distinct means and a nondegenerate line equal to the orthogonal complement. The paper derives this in the n + 2 case by ordinary linear algebra. The group identification and dimension, exclusion of shorter presentations by splitting, the small-dimension obstruction and the fifth-moment consequence are also paper arguments.

The proof uses no declared local axioms or admitted proofs. The checker accepts only the standard dependencies `propext`, `Classical.choice` and `Quot.sound` in the printed axiom reports. It checks signatures and rejects six weaker replacements. Its replay uses Lean's kernel. It does not run an independent proof assistant or certify the Python output.
