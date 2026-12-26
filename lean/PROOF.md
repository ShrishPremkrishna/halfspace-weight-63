# Guide to the proof

## From an affine form to a sorted vector

Start in [GMain](Half/GMain.lean). The proof moves the threshold to remove ties and uses a new sign to make the form homogeneous. After normalization, reflection, sorting and padding, a counterexample would give a `Bad` vector. Its absolute first moment would be less than $\sqrt{63/100}$.

- [Defs](Half/Defs.lean) — The cube, linear forms and the degree-one weight.
- [Cube](Half/Cube.lean) — Expand linear forms and expectations, including the degree-one Bessel bound.
- [Directions](Half/Directions.lean) — Normalize vectors and analyze signed pairs and changes of sign.
- [Affine](Half/Affine.lean) — One more sign, removal of ties and coordinate reflection.
- [Profiles](Half/Profiles.lean) — Sorted vectors, score bounds and the two sharper tests.
- [Reduction](Half/Reduction.lean) — Reduction from affine halfspaces to sorted unit vectors.

## Projections and small blocks

Project onto a block of $h$ twos and $k$ ones, with even $k$. Its score is the sum of the first $h$ entries plus the sum of the first $h+k$ entries. The support test tracks ties as well as changes of sign. Two coupled pairs give the special caps $1.18$ and $1.84$.

- [Szarek](Half/Szarek.lean) — The sharp first-moment bound and the two-coordinate test.
- [Fourier](Half/Fourier.lean) — The cosine integral for absolute value and bounds on its factors.
- [Wallis](Half/Wallis.lean) — Period folding and Wallis estimates for powers of cosine.
- [Mean](Half/Mean.lean) — Bound the free absolute mean away from its minimum outside the large-pair case.
- [Slices](Half/Slices.lean) — Fixed-sum slices, central binomial probabilities and averaging.
- [SliceCube](Half/SliceCube.lean) — Independent signs beside a slice and enumeration of two and four signs.
- [Walk](Half/Walk.lean) — A reversible walk on a slice times a cube.
- [Variance](Half/Variance.lean) — The second moment on the product space.
- [SliceMoment](Half/SliceMoment.lean) — A lower bound for the absolute moment on the balanced slice.
- [Projection](Half/Projection.lean) — Support tests for tied forms and even flat blocks.
- [JointTest](Half/JointTest.lean) — A common support test for two pairs.
- [SmallBlocks](Half/SmallBlocks.lean) — The first two and first four coordinates.

## Mixed blocks and the score table

Random matchings realize each fixed-sum slice. Lower bounds for the matched energy control perturbations perpendicular to the block. Two additional estimates handle one or two leading twos. The rational checker turns 269 proposed scores and the elementary cases into bounds for all blocks with $0<4h+k\le64$.

- [Permutations](Half/Permutations.lean) — Center the two groups and average over permutations.
- [Matching](Half/Matching.lean) — Uniform partial matchings and their expected energy.
- [TieLevels](Half/TieLevels.lean) — Directional lower bounds and averaging over tie levels.
- [Mixed](Half/Mixed.lean) — Optimize the transverse direction for blocks of twos and ones.
- [SharpLayers](Half/SharpLayers.lean) — An auxiliary flip and the decomposition of the two smallest mixed cases.
- [Near](Half/Near.lean) — Sharper bounds for one or two twos and assembly of the score estimates.
- [ScoreData](Half/ScoreData.lean) — Packed score caps and witnesses.
- [ScoreChecker](Half/ScoreChecker.lean) — Integer block counts and rational arithmetic for the score tests.
- [ScoreSound](Half/ScoreSound.lean) — Every successful score test yields a cap on the corresponding block.
- [ScoreReplay](Half/ScoreReplay.lean) — Kernel evaluation of the 17 score rows.

## Finite cosine tests

For each of four rows, interpolate between 1,601 points on $[0,5]$. Evenness and a bound on the total weight extend the minorant to the line. Averaging replaces each cosine by a product of cosines. A positive product near the origin rounds to a block whose number of ones is even.

- [Arithmetic](Half/Arithmetic.lean) — Integer enclosures for cosine and the exponential.
- [CosineWeights](Half/CosineWeights.lean) — The four nonnegative weight rows.
- [MeshA](Half/MeshA.lean) — Endpoint inequalities for the first two rows.
- [MeshB](Half/MeshB.lean) — Endpoint inequalities for the other two rows.
- [Taylor](Half/Taylor.lean) — Taylor bounds for cosine with directed rounding.
- [Minorant](Half/Minorant.lean) — Interpolate the cosine minorant and apply it to a sign sum.
- [Product](Half/Product.lean) — Product bounds for exposed coordinates and the remaining tail.
- [Distance](Half/Distance.lean) — Rounding an integer profile and bounding the product of cosines.
- [EvenLattice](Half/EvenLattice.lean) — A positive product gives a sorted block with even parity.
- [Shell](Half/Shell.lean) — Lower bounds on distances to the even lattice.
- [DistanceData](Half/DistanceData.lean) — Distance bounds and the exceptions requiring the current box.
- [DistanceReplay](Half/DistanceReplay.lean) — Check the distance tables against all relevant blocks.

## Covering the root

Each cut restricts an exposed interval or exposes one more coordinate. Sorting tightens the two children while preserving coverage. The 2,301 leaves either violate an elementary constraint or force the absolute first moment to be too large. The full tree has 4,601 nodes.

- [Tree](Half/Tree.lean) — The tree checker and proof that every passing subtree excludes its box.
- [TreeData1](Half/TreeData1.lean) — Check subtrees 0–59 (321 leaves).
- [TreeData2](Half/TreeData2.lean) — Check subtrees 60–132 (322 leaves).
- [TreeData3](Half/TreeData3.lean) — Check subtrees 133–190 (340 leaves).
- [TreeData4](Half/TreeData4.lean) — Check subtrees 191–246 (334 leaves).
- [TreeData5](Half/TreeData5.lean) — Check subtrees 247–309 (356 leaves).
- [TreeData6](Half/TreeData6.lean) — Check subtrees 310–373 (374 leaves).
- [TreeData7](Half/TreeData7.lean) — Check subtrees 374–433 (254 leaves).
- [TreeRoot](Half/TreeRoot.lean) — Reassemble the checked subtrees into a proof at the root.
- [Certificate](Half/Certificate.lean) — Apply the verified score, mesh and distance tables.
- [GMain](Half/GMain.lean) — Combine the projection and tree estimates, then undo the affine reduction.
- [Audit](Half/Audit.lean) — Print the definitions, the single theorem and its axioms for comparison.
