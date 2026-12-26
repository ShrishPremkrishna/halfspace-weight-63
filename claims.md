# From the paper to the Lean statements

The tables use names relative to `Halfspace`. Each file name refers to a module in [lean/Half](lean/Half). See [the proof guide](lean/PROOF.md) for the flow of the argument and [the verification instructions](lean/README.md) for the kernel checks.

A light vector is `G.Bad (63/100) a`, and the statement that C is a cap for the block of h twos and k ones is `G.Cap (63/100) h k C`. The score s_{h,k}(a) is `G.score a h k`, S(ν, v) is `G.slope ν v`, p_k is `Y.pn k` and m_k is `Y.m0 k`. In Section 4, M, U, P, J, Θ, Λ are `G.twoMean`, `G.offMean`, `G.tieMass`, `G.tieFirst`, `G.bSq`, `G.aSq`. The product P_{j/5}(a) is `G.Cert.prodAt a j`. In the finite calculation all numbers are natural numbers, with the scales `G.Cert.Q` = 10⁶ for coefficients, `G.Cert.B` = 10⁹ for weights and `G.Cert.P` = 10¹² for cosines and exponentials.

## Introduction and reduction

| Statement | Lean | File |
|---|---|---|
| Theorem 1.1 | `weight_ge_63` | GMain |
| (1.1), the cube, the form and the mean; the weight is written out in Theorem 1.1 | `Cube`, `sg`, `lin`, `Ex` | Defs |
| (1.2) | `W_ge_abs` | Directions |
| (1.4) | `szarek` | Szarek |
| (1.4) with a constant | `G.shifted_lower` | JointTest |
| W(a) in Section 2 | `W` | Defs |
| Definition 2.1 | `G.Bad` | Profiles |
| Lemma 2.2 | `G.reduce` | Reduction |
| removing the ties, the additional bit | `Y.remove_ties`, `W_cons` | Affine |
| signs, sorting, padding, normalization | `X.reflect`, `G.sort_weight`, `G.pad_weight`, `G.normalize_bad` | Affine, Reduction, Reduction, Reduction |
| a₁ ≤ F(a) | `abs_le_first` | Szarek |
| (2.1) | `G.slope` | Projection |
| Lemma 2.3 and its pointwise inequality | `G.switch_test`, `Y.pair_point` | Projection, Directions |
| Corollary 2.4, the decomposition, the inequality and the test (2.2) | `G.perpendicular`, `G.projected_test`, `G.score_test` | Projection |

## The first two and the first four coefficients

| Statement | Lean | File |
|---|---|---|
| Lemma 3.1 | `G.joint` | JointTest |
| the table of its proof | `G.pairs_order` | JointTest |
| F(ν) = 5/4 and S(ν, v) ≥ 0.175 | `G.pairs_moment`, `G.joint_slope` | JointTest |
| Lemma 3.2 for unit vectors and in general | `G.large_pair`, `G.large_pair_raw` | SmallBlocks |
| its first estimate, by Haagerup's method | `Y.cube_integral`, `Y.radius_le` | Mean |
| its second estimate | `Y.pair_moment` | Szarek |
| the table of its proof | `Y.cube_row`, `Y.radius_lower`, `Y.pair_numeric` | Mean |
| Proposition 3.3 | `G.small630` | SmallBlocks |
| its first part | `G.pair_slope`, `G.large_tail`, `G.pair_case` | SmallBlocks |
| its second part: e₁, e₂, e₃, the claims s₁ > 1 and ρ < 0.1, the conclusion | `G.slope_four`, `G.chord_four`, `G.four_scalar`, `G.four_case` | SmallBlocks |

## Blocks of twos and ones

| Statement | Lean | File |
|---|---|---|
| (4.1), caps, and √d as a cap | `G.score`, `G.Cap`, `G.trivialCap` | Profiles |
| Lemma 4.1 | `Y.form_lower` | SliceMoment |
| (4.3) and the test for flat blocks | `G.flat_moment`, `G.flat_slope`, `G.flat_cap` | Projection |
| F(ν) = M | `G.mixed_mean` | Matching |
| M, U, P, J as finite sums | `G.block_formula` | Permutations |
| Proposition 4.2 (i) | `G.slope_zero` | Mixed |
| Proposition 4.2 (ii), with the test (2.2) | `G.mixed_row` | Mixed |
| the means and L₁² + L₂² + L₃² = 1 − ζ² | `G.Groups.means`, `G.Groups.energy` | Permutations |
| the term off the ties | `G.off_sq` | Mixed |
| the matching of a slice | `G.matching` | Matching |
| (4.5) | `G.tie_support`, `G.tie_sq` | TieLevels |
| the two numbers in (4.5) are nonnegative | `G.tie_bounds` | TieLevels |
| (4.6) | `G.mixed_optimize` | Mixed |
| Proposition 4.3 (i), with the test (2.2) | `G.one_row` | Near |
| the flip of one sign and Jensen's inequality | `G.flip_sum`, `G.flip_jensen`, `G.layer_flip` | SharpLayers |
| Proposition 4.3 (ii), with the test (2.2) | `G.two_slope`, `G.two_row` | Near |
| the two parts of the tie for h = 2 | `G.two_center`, `G.two_other` | Near |
| The table of caps and Table 1 | `G.caps630`, `G.score630` | ScoreData, ScoreReplay |

## The finite sums of cosines

| Statement | Lean | File |
|---|---|---|
| The four lists | `G.Cert.row0`, `G.Cert.row1`, `G.Cert.row2`, `G.Cert.row3` | CosineWeights |
| Proposition 5.1 | `G.Cert.minorant` | Minorant |
| G ≤ 5 outside of [−5, 5], G is even | `G.Cert.series_max`, `G.Cert.series_even` | Minorant |
| the error of the chord | `G.Cert.series_support`, `G.Cert.interpolate` | Minorant |
| (5.1) for the four lists | `G.Cert.mesh0`, `G.Cert.mesh1`, `G.Cert.mesh2`, `G.Cert.mesh3` | MeshA, MeshA, MeshB, MeshB |
| Corollary 5.2 | `G.Cert.weighted_mean` | Minorant |

## The products and the covering

| Statement | Lean | File |
|---|---|---|
| (6.1) | `G.Cert.Fits` | Product |
| Lemma 6.1 | `G.Cert.cos_decay`, `G.Cert.Fits.central_bound` | Product |
| Lemma 6.2 | `G.Cert.interval_dist`, `G.Cert.tail_dist`, `G.Cert.Fits.side_bound` | Product |
| \|cos y\| ≤ exp(−dist(y, πℤ)²/2) | `abs_cos_le` | Fourier |
| Lemma 6.3 | `G.Cert.positive_block` | EvenLattice |
| the four lower bounds for the exponent: d > 64, caps, box, zero | `G.Cert.far_cost`, `G.Cert.delta_bound`, `G.Cert.Fits.score_le`, `G.Cert.lattice_bound` | Shell |
| the table of distances | `G.Cert.table630_ok` | DistanceReplay |
| The two kinds of cuts cover the box | `G.Cert.Fits.cut` | Tree |
| Leaves that are rejected at once | `G.Cert.Fits.accepted` | Tree |
| (7.1) excludes a light vector | `G.Cert.passes_sound` | Minorant |
| Proposition 7.1: soundness of the check, the root, the conclusion | `G.Cert.verify_safe`, `G.Cert.root630`, `G.far630` | Tree, TreeRoot, GMain |
| Enclosures of π, the cosine and the exponential | `G.Cert.piLo_le`, `G.Cert.pi_le`, `G.Cert.taylor12`, `G.Cert.taylor18`, `G.Cert.gaussian_hi` | Taylor |

The numbers of nodes, leaves and exposed coefficients in Section 7 and the numbers of blocks in Section 4 describe the certificate. `global_630_check.py` and `check.py` count them, and `test_certificate.py` compares the certificate with the data in Lean. The formula (5.3) describes how the weights were found. It is not used in the proof. `check.py` compares it with the weights.
