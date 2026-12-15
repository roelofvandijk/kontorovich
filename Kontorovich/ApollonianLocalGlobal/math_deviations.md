# Notes on the formalization of the Bourgain–Kontorovich density theorem

[On the local-global conjecture for integral Apollonian gaskets](https://doi.org/10.1007/s00222-013-0475-y) · Jean Bourgain and Alex Kontorovich, with an appendix by Péter P. Varjú · *Inventiones Mathematicae* 196 (2014), 589–650.

These notes compare the published argument with the Lean proof of Theorem 1.2. The Lean proof follows the circle method of the paper. It combines the four error estimates directly in place of Theorems 3.1 and 3.2. The statements corresponding to Theorems 7.3, 8.5 and 9.5 bound three parts of the same normalized minor-arc integral. Other intermediate results are specialized to the orbits, caps and weights used in the proof. The references follow the numbering in the paper. Page numbers count from the title page of the publisher’s PDF.

[Blueprint](../../docs/index.html) · [Lean witnesses](PaperCorrections.lean) · [Formalization status](plan.md)

**Corrections and clarification**

The proof of Theorem 1.2 requires a power saving in the exceptional-set estimate. The vector stabilizer in (5.14) has larger index than (5.15) asserts, which increases the error bound in the major arcs. At even moduli the complete sum estimate in Lemma 5.5 requires a larger constant. Both estimates still give the required power saving.

- **Correction to the proof of Lemma 5.1, (5.7)–(5.8)**. Right translation conjugates the perturbation by the coset representative $c$, so the comparison following (5.8) is not uniform in $c$. Centering the bump in the chart $g=c^{-1}u$ restores uniformity.
- **Correction to the index bound (5.15) in the proof of Lemma 5.2**. The stabilizer in (5.14) fixes a vector. Its index at primes $p\ge 5$ has order $p^3$. The printed order $p^2$ applies to the stabilizer of the line through that vector.
- **Correction to the proof of Lemma 5.3, (5.22)**. If $\gamma_1\gamma_2=\gamma_0h$, the annular condition on p. 27 should apply to $\gamma_1^{-1}\gamma_0h$, while the bend and phase depend on $\gamma_0h$.
- **Correction to the bound in Lemma 5.5, (5.26)**. The stated inequality fails at $q_0=2$. For primitive forms the uniform bound is $|S_f|\le\sqrt{2/q_0}$, with the same exponent as in (5.26).
- **Correction to the proofs of Lemmas 5.10–5.11, (5.42)–(5.44)**. The square completion and the root congruence use the determinant $a^2$. The discriminant is $-4a^2$. Counting roots gives an upper bound for the number of classes.
- **Clarification of the proof of Lemma A.4**. In Varjú’s induction the three factors start at the identity and every subsequent correction is divisible by $16$. The resulting congruence modulo $16$ justifies the determinant calculation on p. 58.

## §1

### Theorem 1.2

Theorem 1.2 bounds the number of admissible integers up to N that do not occur as curvatures in a fixed primitive integral gasket by O(N^(1−η)).

The Lean proof makes the dependence on the packing explicit. There is a single rational η ∈ (0,1) such that for every packing P there is a constant C(P) > 0 giving the bound C(P)N^(1−η) for every integer N ≥ 1. The estimates on the group determine η. The choice of the initial quadruple enters the constant. Admissibility is defined by solvability modulo every positive integer.

Theorem 1.2 asserts that η is effectively computable. The paper does not give a numerical value.

The Lean proof obtains a lower bound a = 3^(−11234000) for the scalar gap in (4.6) and a common saving b = a/16000 for the two families of caps used in (4.10). The first bound follows from the congruence expansion estimate in Appendix A, a weighted Poincaré inequality on a compact box, and estimates in the cusps and along paths joining generator translates. The second uses the decay exponent Θ = δ−a/8 and the Hölder exponent q = (δ−1)/4 for the Riesz transform in squared chordal distance. The corresponding decay exponent along the ray is 2q = (δ−1)/2.

The reflection estimates give δ−1 ≥ 1/100. Thus g = min(1/400, a/8, b)/22 = b/22 is a common margin for the estimates in §§5–9. The resulting exponent is η = (g/240)(g²/384)²/100000. The proof gives no numerical value for C(P).

[PrimitiveIntegralPacking.theorem_1_2](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking.theorem_1_2) · [PrimitiveIntegralPacking.theorem_1_2_effective](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking.theorem_1_2_effective) · [explicitEta](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.explicitEta) · [exists_explicit_counting_approx](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.exists_explicit_counting_approx)

## §2

### (1.2), (2.1)–(2.4)

The paper starts from the root quadruple (1.2). Equation (2.4) records the inclusion of the bends obtained by even reflection words in the set of curvatures.

The Lean proof starts from a labelled frame of four mutually tangent oriented circles or lines, allowing repeated bends. The Gram matrix in curvature–center coordinates identifies replacement of one circle with a Descartes reflection. Cancellation of consecutive equal reflections identifies reduced words with recursive gap filling. Changing the initial frame gives the disjointness of interiors. A line has bend zero and hence contributes no positive curvature.

To recover a specified coordinate of an odd word, append a reflection at a different label. This preserves that coordinate and makes the length even. Thus the two sets of positive bends in (2.4) coincide.

[PrimitiveIntegralPacking.gasketBends_eq](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking.gasketBends_eq) · [LabelOrbits.lean](LabelOrbits.lean)

### (2.6)

The paper describes ρ in (2.6) as a homomorphism. Acting on columns of coefficients, the displayed block sends a symmetric matrix M to gᵗMg. Consequently ρ(gh) = ρ(h)ρ(g). For the generators T₁ and T₂, the upper left entries of the three-dimensional blocks of ρ(T₁T₂) and ρ(T₁)ρ(T₂) are 25 and 1, respectively. Reversing the order of the words leaves the set equality (2.8) unchanged.

The Lean calculation with T₁ and T₂ checks the order of multiplication in (2.6). The proof of Theorem 1.2 bypasses this map. It constructs the words by shear descent in (2.8)–(2.12) and uses the left Hermitian action X ↦ gXg* for the spin representation.

[spin_pullback_order](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_pullback_order) · [ShiftedForms.lean](ShiftedForms.lean) · [lemma_2_2_generators](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.lemma_2_2_generators) · [spin_group_iff](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_group_iff)

### (2.8)–(2.12)

The paper completes (2x,y) to the second column of a matrix in the principal congruence subgroup of level two.

The Lean proof applies the shears u ↦ u ± 2y and y ↦ y ± 2u to (u,y) = (2x,y). Coprimality and the oddness of y permit descent to (0,±1). Each shear is a pair of reflections, so reversing the descent gives a word representing the value of the form as a bend for any labelling of the initial frame.

[ShiftedForms.lean](ShiftedForms.lean)

### (2.17)–(2.18), Lemma 2.2

With column vectors the matrix preceding (2.18) acts on H = ((x,y+iz),(y−iz,−w)) by H ↦ g*Hg, where * denotes conjugate transpose. This reverses multiplication as in (2.6). Over the reals the spin covering has image the identity component of the special orthogonal group. For example, −I₄ preserves F and has determinant one but exchanges the two time orientations.

The three matrices in Lemma 2.2 agree with (A.1) up to the sign of the second matrix. For A = ((1,i),(0,1)), the Lean proof computes A⁻¹gA for each printed matrix and multiplies the upper and lower off-diagonal entries by −i and i respectively. The resulting matrices are γ₁, −γ₂ and γ₃ of (A.2). Both generating sets include both signs.

In these coordinates the Lean proof uses the left action X ↦ gXg*. The Hermitian matrix of (a,b,c,d) has diagonal entries 4(b+d), c+d and upper right entry −a+b+c+d+2id. Its determinant is −F. The generators act by S₂S₁, S₃S₁ and S₄S₁, so every even word lifts, with kernel ±I. Inverting the coordinate map involves division by four. Congruence of spin matrices modulo 4q therefore gives congruence of the induced vectors and rows modulo q.

[SpinOrbit.lean](SpinOrbit.lean) · [spin_vector_congruence](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_vector_congruence) · [spin_row_congruence](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_row_congruence)

### Lemma 2.3(1)

The paper invokes Fuchs’s isomorphism Γ/Γ(q) ≅ ∏ Γ/Γ(pᵏ), with pᵏ running over the exact prime powers dividing q. The Lean proof does not establish this group isomorphism.

The Euler factors require the product decomposition of the orbits. The Lean proof derives it from the polynomial formula following (2.6) for (SⱼSᵢ)ᵐ, after permuting labels. For coprime moduli choose m congruent to 1 modulo the first and 0 modulo the second. Replacing each reflection pair by its mth power realizes the given word at the first level and the identity at the second. Concatenating the word obtained with the levels interchanged realizes any prescribed pair of orbit points. This includes levels divisible by 2 or 3.

[localOrbit_crt](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.localOrbit_crt)

### Lemma 2.3(2), (2.19)

Equation (2.19) identifies the congruence image with SO_F for levels prime to 6. If SO_F denotes all determinant-one isometries of the reduced form, it contains −I modulo 7.

The Lean proof shows that no even reflection word acts as −I modulo 7. For a putative spin lift g = ((a,b),(c,d)), applying its action to E₂₂ and E₁₂+E₂₁ forces b = 0, d = −conj(a) and a = −conj(a) modulo 7. The determinant condition would imply Im(a)² = −1 modulo 7. Thus the image cannot be the full group in this interpretation. The density calculation uses transitivity on cone vectors.

A separate finite enumeration gives index two at both primes. At p = 5 the image has order 7,200 in a group of order 14,400. At p = 7 the orders are 58,800 and 117,600. These counts were computed outside Lean by closing the reflection group under its four generators and enumerating ordered bases with the prescribed Gram matrix. In each enumeration, multiplication by a reflection exchanges the two determinant signs.

[even_omits_neg_identity_seven](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.even_omits_neg_identity_seven)

### Lemma 2.3(2)

The paper uses the group description in Lemma 2.3(2) to pass from the orbit to primitive vectors on the cone.

For p ≥ 5 the Lean proof establishes transitivity on the nonzero cone vectors modulo p directly. Two shears connect points in a slice with a prescribed nonzero coordinate. Varying another coordinate connects the slices. The prime density is therefore the proportion of points of the cone with the prescribed coordinate, independently of a presentation of the full group.

[PrimeAction.lean](PrimeAction.lean)

### Lemma 2.3(3)

Lemma 2.3(3) describes the image modulo 2ᵏ as the full inverse image of the image modulo 8. Consider the scalar matrix 9I₄ modulo 16. It reduces to the identity modulo 8. Since 9² ≡ 1 modulo 16, it has determinant one and preserves both F and its Gram matrix modulo 16.

Its first column cannot lift to the first column of an integral isometry. Every lift (9+16x,16y,16z,16t) has F ≡ 17 modulo 32, whereas an integral isometry would give F = 1. The Lean proof checks this obstruction for every lift of the column. Its separate calculation for diag(9,9,1,1) concerns preservation of F as a function on (ℤ/16)⁴. The example concerns the choice of ambient group and does not apply if liftability is imposed. The local density argument uses integral reflection words, for which liftability is automatic.

The paper deduces the restrictions at 2 and 3 from stabilization of the group images at 8 and 3.

The Lean proof establishes the corresponding statement for a single coordinate. Powers of reflection pairs translate the coordinate within a reduction fibre. Summing the Ramanujan weights over the fibre gives zero at 2ᵉ for e > 3 and at pᵉ for odd p and e > 1. Thus the local factors at 2 and 3 depend only on reduction modulo 8 and 3, respectively.

[dyadic_nonlift](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.dyadic_nonlift) · [orbitTerm_dyadic_high](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.orbitTerm_dyadic_high) · [orbitTerm_odd_high](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.orbitTerm_odd_high)

### Remark 2.4

Remark 2.4 allows any of the four coordinates modulo 24. The major-arc calculation uses the fourth coordinate. Every reflection preserves the parity of each coordinate. Applied to (−11,21,24,28), this gives an even fourth coordinate throughout the orbit, excluding 21 at that label.

The Lean proof chooses a label for each admissible integer before summing over moduli. If every label failed at some modulus, the product of those four moduli would exclude all labels, contrary to admissibility. A reflection at a different label adjusts the parity of the word. Relabelling now permits use of the fourth-coordinate calculation at every modulus for that integer.

[PrimitiveIntegralPacking.gasket_admissible](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking.gasket_admissible) · [orbit_parity](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.orbit_parity) · [admissible_fixed_label](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.admissible_fixed_label) · [label_admissible_iff_mod24](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.label_admissible_iff_mod24)

## §3

### (3.1)–(3.3)

The paper sets TX² = N and imposes open annular conditions on the two orthogonal factors in (3.3). Different factorizations of a product contribute separately.

On [N,2N) the Lean proof takes T = (2N)^(1/100) and CTX² = (81/1000)·2N, where C is the leading coefficient in the chosen parabolic direction. This places the targets in the interval used for the real lower bound in Lemma 5.4. The squared Frobenius norm of each spin factor lies in [Y,2Y), so its count is the difference of two strict ball counts. Choosing one lift from each central pair removes the multiplicity from ±I while retaining every ordered factorization.

[shell_spatial_scale](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_spatial_scale)

### (3.2), (5.11), (6.2)–(6.3), (8.6)

The paper fixes the ratio of the two factor scales by (5.11) and the height estimate (5.21). It then chooses the major-arc parameters, the Möbius cutoff and the threshold for common divisors.

For the margin g in §1 the Lean proof sets f = g/64, α = fg/6, ρ = g/240 and r = ρα²/1000. The factor scales are T^f and T^(1−f). The major denominator cutoff, Möbius cutoff and common-divisor threshold are the ceilings of T^ρ, T^(10r) and T^(ρα/10), respectively. The tent width on [N,2N) is T^(2ρ)/(4N).

The phase estimate uses T^(2ρ+5d), with d = r/100000, to absorb fixed constants in the coset estimate. These powers allow for the number of vector classes in (6.6), the local constants in (5.31) and the multiplicities in (9.12). The resulting exceptional-set exponent is r/100.

[EffectiveSaving.lean](EffectiveSaving.lean) · [shell_scale_selection](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_scale_selection)

### (3.5)

In (3.5) the paper weights the two variables by a smooth nonnegative function Υ supported on [1,2] with integral one.

The Lean proof chooses a smooth bump B supported on [1,2], with 0 ≤ B ≤ 1 and B = 1 on [5/4,7/4]. For M = ∫ B it takes Υ = B/M. Multiplying the product of the two normalized weights by M² gives B(2x/X)B(y/X). The weight is at most one everywhere and equals one on the interior rectangle used in Lemma 5.4. Multiplication by M² preserves the set of represented integers.

[bkWeightedUpsilon_eq](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bkWeightedUpsilon_eq) · [bkSpatialBox_grid](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bkSpatialBox_grid) · [bkSpatialBox_core](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bkSpatialBox_core)

### (3.8)–(3.11)

The paper bounds the tail of Möbius inversion by counting pairs for which d divides both 2x and y, with d ≥ U.

The Lean proof counts ⌊X gcd(d,2)/d⌋⌊Y/d⌋ such pairs in [1,X] × [1,Y]. Keeping the factor gcd(d,2) gives an upper bound of 4XY/U after summation, before multiplication by the total word weight. For the corresponding major-arc tail the proof sums over words at each pair before taking absolute values, so the coset estimate still applies to the signed sum.

[count_tail_le_rectangular](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.count_tail_le_rectangular)

### Theorems 3.1–3.2

Theorem 3.2 bounds the major term from below and the error in mean square. The paper deduces Theorem 3.1 for the truncated count and then transfers the lower bound to the exact count outside an exceptional set.

The Lean proof estimates the exceptional set directly. After multiplying the word weights by T^(1−δ+3r/2), denote the exact and truncated counts by R and Rᵁ and their major terms by M and Mᵁ. When R = 0 the triangle inequality and t² ≥ t−1 give the inequality

1 ≤ max(0,2−M) + ∣R−Rᵁ∣ + ∣M−Mᵁ∣ + (Rᵁ−Mᵁ)².

Each summand is nonnegative, so the last partial dyadic interval can be enlarged to a full one. The Lean proof includes 2ᵏ in the shell [2ᵏ,2ᵏ⁺¹). Although the real-window estimate includes this endpoint, the final comparison requires the lower bound only for n ≠ 2ᵏ. At n = 2ᵏ it bounds the major-term shortfall by two using nonnegativity. Summing over labels, classes modulo 24 and dyadic intervals gives the exponent in Theorem 1.2 without separate statements of Theorems 3.1 and 3.2.

[spin_shell_bounds](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_shell_bounds) · [shell_family_of_large](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_family_of_large) · [ShellBounds.lean](ShellBounds.lean) · [shell_family_of_word_counts](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_family_of_word_counts)

### (3.15)–(3.24)

The paper takes M = XT in Dirichlet approximation, periodizes the tent and splits the Parseval integral into three ranges with transitions at Q₀ and X.

The Lean proof takes M = ⌈TX⌉ and replaces the second transition by L = ⌊X/T^ε⌋, with ε = r/1000. The ranges are q < Q₀, Q₀ ≤ q < L and L ≤ q ≤ M. The factor T^ε permits summation of the Fourier tails in the intermediate range.

Nonnegativity permits overlap in the Farey cover of the integral. The major tents have disjoint supports. On a small arc the multiplier is bounded by min(1,∣β∣/w), where w is the tent width, giving (3.22) and (3.23) together. Absolute convergence of the Fourier series of the tent justifies the use of this multiplier in Parseval’s identity.

[farey_three_ranges](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.farey_three_ranges) · [small_arc_energy](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.small_arc_energy)

## §4

### §4.1

The paper works on the hyperbolic quotient of the geometrically finite Apollonian group.

To define the quotient integrals, the Lean proof constructs measurable representatives at each level. It doubles a reflection chamber across face zero. Writing t = ∑ᵢ xᵢ and fᵢ = t−2xᵢ, the inequalities are fᵢ ≥ 0 and fᵢ+2f₀ ≥ 0 for i ≠ 0. Minimizing the Hermitian trace and resolving ties selects a representative. For the frame quotient the proof also chooses a representative in each orbit of the finite stabilizer.

[chamber_cover](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.chamber_cover) · [h3BaseDomain_fundamental](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.h3BaseDomain_fundamental)

### Theorem 4.1

Theorem 4.1 describes the continuous spectrum above 1 and the discrete spectrum below 1. For δ > 1 it identifies the bottom eigenvalue as λ₀ = δ(2−δ).

For the Apollonian group the Lean proof normalizes the Poisson transform of the boundary measure to obtain a positive eigenfunction with this eigenvalue and bounds the Rayleigh quotient on its orthogonal complement on each congruence cover. The decay estimate uses this separation. The formalization does not give the full spectral decomposition for general geometrically finite groups.

[patterson_sullivan_square_integrable](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.patterson_sullivan_square_integrable) · [bk_counting_inputs_effective](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_counting_inputs_effective)

### Remark 4.2

Remark 4.2 identifies δ with the Hausdorff dimension of the gasket and quotes the approximation δ ≈ 1.3.

The Lean proof takes δ to be the abscissa of convergence of the orbital series of the signed spin group. The proof applies the four reflections to the orbit of the auxiliary vector (1,1,1,1). Estimates for sums of inverse powers of the height give 101/100 ≤ δ ≤ 7/4. The inequality δ > 1 gives square integrability of the ground state and a positive saving in (9.12). The quantitative lower bound gives (δ−1)² ≥ 1/10000 in the proof of (4.6), κ = min(δ−1,1/2) ≥ 1/100 and q = (δ−1)/4 ≥ 1/400 in the proof of (4.10).

[Growth.point_word](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.Growth.point_word) · [Growth.exponent_bounds](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.Growth.exponent_bounds)

### (4.3)

In (4.3) the paper describes the Patterson–Sullivan measure as the weak limit of normalized orbital sums as s decreases to δ.

The Lean proof works with the angular projections of the orbital probabilities at level one. Full measure of the conical limit set and absence of parabolic atoms enter the proof of divergence at δ. The boundary measure theorem gives positive mass to neighborhoods of the parabolic directions used in (5.23). For ν-almost every center it gives an upper bound on the mass of a cap of radius exp(−t) for all t > 0. The Lean proof deduces ν(B(z,r)) ≤ C r^κ at every center, with κ = min(δ−1,1/2), to choose the moving caps in (5.23). A separate argument uses divergence at δ to establish the conformal transformation law for the limiting measure.

[spin_boundary_probability_and_cap_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_boundary_probability_and_cap_bound) · [spin_cap_of_global_measure_explicit](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_cap_of_global_measure_explicit) · [boundary_cluster_conformal_integral](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.boundary_cluster_conformal_integral)

### (4.3)–(4.5)

The paper uses the Patterson–Sullivan ground state and its lifts to finite covers.

The Lean proof integrates the Poisson kernel against the boundary measure and differentiates to obtain eigenvalue δ(2−δ). To verify square integrability, it periodizes at the north cusp with period four, moves the six cusp regions of the chamber to that cusp by normalizers, and treats the reflected half by translation by two. Away from the cusps the power of the height near zero is 2δ−3 > −1. Summing over the finitely many sheets gives square integrability on each cover.

[patterson_sullivan_square_integrable](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.patterson_sullivan_square_integrable) · [h3_doubled_l2](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.h3_doubled_l2)

### Theorem 4.3

Theorem 4.3 states a uniform lower bound for λ₁(q)−λ₀. Varjú cites Bourgain–Gamburd–Sarnak [13] for the passage from expansion of the finite quotients to the geometric gap.

The Lean proof bounds the Rayleigh quotient on the orthogonal complement of the ground state, a formulation that also covers levels with no second discrete eigenvalue. To obtain a numerical bound for the fibre average, the proof first estimates the normalized ground state φ on the base. The IMS localization inequality contributes 1024/8000². Including the auxiliary cutoff gives an error at most 1280/8000². Since 1−λ₀ = (δ−1)² ≥ 1/10000, the mass of φ² outside the height sublevel K₁ = {z ∈ D₀ ∣ H(z) ≤ T₁} is at most 1/5, hence less than 1/4. Here D₀ is the base fundamental domain and H is the height. The proof encloses K₁ in a single box. The pointwise Poisson kernel bounds give a Harnack ratio on the box in which the normalization of φ cancels. A weighted Poincaré inequality on this box then gives the base gap.

For functions of mean zero on each fibre, expansion of the finite quotient bounds the variance by displacements under the generators. Integration along paths joining generator translates bounds these displacements by the energy. The bounds for the speeds and overlaps of the tubes are independent of the level. Combining the two estimates gives λ₀ + 3^(−11234000) as a lower bound for the Rayleigh quotient on every cover.

[bkH3_eigen_tail_lt_quarter](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bkH3_eigen_tail_lt_quarter) · [bkH3_level_one_base_gap_explicit](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bkH3_level_one_base_gap_explicit) · [varju_theorem_A1_effective](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_theorem_A1_effective) · [bk_apollonian_combinatorial_to_geometric_effective](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_apollonian_combinatorial_to_geometric_effective)

### §4.3

The paper invokes spectral duality [24] to pass from the scalar gap to exclusion of complementary series above a threshold.

The Lean proof argues by contradiction. Weak containment at an excluded parameter gives approximate spherical vectors. Smoothing with a radial bump produces a scalar test function on the cover. Comparing the smoothed energy kernel with the spherical test kernel gives a Rayleigh quotient below the lower bound in (4.6). This deduction uses the scalar inequality directly on the smoothed functions.

[bk_spherical_rayleigh_witness](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_spherical_rayleigh_witness)

### Theorem 4.4

Theorem 4.4 cites Kontorovich–Oh [33, Proposition 5.3] and states (4.8) at the threshold Θ for exclusion of complementary series. In the proof of Proposition 5.3 (pp. 26–27), Kontorovich and Oh decompose the representation as a direct integral over the unitary dual. For exclusion threshold s₀ they tensor the irreducible constituents with the complementary series of parameter 3−s₀. Their estimate allows an arbitrarily small positive loss in the exponent.

For 1 < τ < 2 the Lean proof assumes that no spherical representation with parameter τ < s ≤ 2 is weakly contained. It obtains (4.8) for every τ < Θ < 2. Including s = 2 excludes invariant vectors, whose diagonal coefficients are constant. The application takes Θ = (δ+τ)/2, so the loss in the exponent still leaves Θ < δ.

The proof splits the representation into the closed span of the translates of K-fixed vectors and its orthogonal complement. On the first summand it integrates the spherical estimate against the spectral measure in a cyclic model.

[bk_mixing_with_gap](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_mixing_with_gap) · [kontorovich_oh_matrix_coefficient](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.kontorovich_oh_matrix_coefficient)

### After (4.7)

After (4.7) the paper uses temperedness of the nonspherical irreducible unitary representations of SL₂(ℂ).

For such a representation the Lean proof considers the maximum absolute matrix coefficient between unit vectors in the lowest K-type along diag(eᵗ,e⁻ᵗ). At a maximizing pair with positive coefficient, a rotation–boost identity bounds the derivative of that coefficient by −2 tanh(t) times its value. Comparison gives the bound cosh(t)⁻² without differentiating the maximum. This supplies a nonzero diagonal coefficient in L^(2+ε) for every ε > 0, as required for the regular-representation norm bound.

[MixingMinimalDecay.lean](MixingMinimalDecay.lean) · [bk_radial_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_radial_bound)

### (4.7)–(4.8)

The paper passes from the irreducible representations in (4.7) to the estimate for smooth vectors in (4.8).

The smoothing argument uses vectors in the full quotient representation. To extend the estimate from irreducibles, the Lean proof first applies the convolution-power argument of Cowling–Haagerup–Howe to the almost square-integrable coefficient. A pure-state argument extends the resulting regular-representation norm bound to the entire nonspherical summand. The K-type coefficient estimates then apply to this summand.

[MixingAlmostL2.lean](MixingAlmostL2.lean) · [bk_nonspherical_norm](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_nonspherical_norm)

### (4.9)

The paper calls the diagonal subgroup M the normalizer of A in K. The full normalizer also contains a Weyl representative that interchanges the poles and sends the Cartan parameter t to −t. For t > 0 the ambiguity preserving the chosen positive parameter is the centralizer M.

The Lean proof uses the diagonal subgroup for the twist and constructs representatives of the two rotation classes. The terminology does not affect the decomposition.

[spin_cartan_exists](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_cartan_exists)

### (4.9)–(4.10)

The paper identifies K/M with S², writes g = s₁ a m s₂⁻¹ in (4.9) and refers to Vinogradov [49, (3.4)]. It leaves the choice of pole implicit. The main term in (4.10) is cδ μ(Φ)μ(Ψ)ℓ(I)T^δ.

The Lean proof uses the forward endpoints of g and g⁻¹ and denotes the boundary measure by ν. For positive Cartan parameter these endpoints are the images of the north pole under s₁ and the south pole under s₂, respectively. This gives the product of boundary masses in (4.10). Testing the image of the north pole under s₂ instead would give ν(Φ)ν(−Ψ), where −Ψ is the antipodal cap.

In the coordinates of Appendix A the cusp z = 2i corresponds to (0,4/5,3/5). A cap of radius 0 < r ≤ 1/5 about this point has positive ν-mass. For every element of the level-one group with positive Cartan parameter, at least one of s₁ and s₂ sends the north pole outside this cap. This example distinguishes the two conventions.

[bisectorCartan_left_inv](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bisectorCartan_left_inv) · [rawBisectorBall_cusp2i_empty](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.rawBisectorBall_cusp2i_empty) · [raw_right_bisector_formula_false](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.raw_right_bisector_formula_false)

### Theorem 4.5

Theorem 4.5 quotes Vinogradov [49] for spherical caps and an arbitrary interval in the twist variable.

The counts in §5 impose no restriction on the twist. The Lean proof integrates over the whole circle and counts both central lifts in the level-one group, with squared Frobenius norm below T and positive Cartan parameter. Two-sided smoothing and matrix coefficient decay give a uniform estimate for the cap families satisfying the boundary bounds used in §5. Arbitrary twist intervals and unrestricted families of caps are outside this statement.

[EffectiveBisector.lean](EffectiveBisector.lean) · [bk_counting_inputs_effective](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_counting_inputs_effective)

### (4.10)

In (4.10) the paper imposes ‖a(γ)‖² < T and obtains the main term cδ μ(Φ)μ(Ψ)ℓ(I)T^δ from Vinogradov’s counting theorem. The Lean proof uses the same cutoff, since the squared Frobenius norm is invariant under the two compact factors. For the full phase interval the leading term is cδ ν(Φ)ν(Ψ)T^δ.

To compute this term for the smoothed count, the Lean proof projects onto the cyclic subspace generated by the ground state. A Sobolev estimate gives continuous representatives in the complementary-series model. The rescaled kernel along the inverse ray converges to a Riesz kernel at the opposite pole. Averaging over rotations then gives the two boundary masses.

Replacing the radial density in the leading term costs O(T). For fixed test vectors the integrated angular error is O(T^(δ−2q)) for 0 < 2q < δ−1. For the smoothed indicator functions this error is multiplied by the product of their Sobolev norms.

In (4.10) the paper states a power saving with implied constant independent of the caps. The smoothing argument in the Lean proof requires an estimate for the mass of a strip of thickness h about each boundary. The ball estimate in the Lean proof has exponent κ = min(δ−1,1/2). Covering the boundary of a fixed cap by O(1/h) balls of radius 2h gives only O(h^(κ−1)), which yields no decay. The proof therefore selects the radii.

For a moving cap of nominal radius r the proof chooses a radius in [r,2r] with strip mass at most D h^κ. The fixed cover uses radii with strip mass at most 8√h. For 0 < h ≤ 1 the two families therefore have the common strip bound max(D,8) h^σ, with σ = min(κ,1/2) ≥ 1/100.

Write a = 3^(−11234000) for the scalar gap bound. The Lean proof takes Θ = δ−a/8 in (4.8), q = (δ−1)/4 for the angular approximation and ε = T^(−u) with u = a/160 for the smoothing radius. The two Sobolev norms contribute ε^(−10). The exponents in the error are bounded by the maximum of Θ+10u, δ−2q+10u, δ−uσ, δ−u and 2u. Since δ−1 ≥ 1/100 and uσ ≥ a/16000, the common saving δ−θ is at least a/16000.

[bcr_model_pair](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bcr_model_pair) · [BisectorRadialErrorAmbient.lean](BisectorRadialErrorAmbient.lean) · [bcrRiesz_holder_explicit](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bcrRiesz_holder_explicit) · [capExplicitSaving](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.capExplicitSaving) · [bk_counting_inputs_effective](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.bk_counting_inputs_effective) · [exists_spin_cap_radius](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.exists_spin_cap_radius) · [exists_bisector_cap_radius](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.exists_bisector_cap_radius)

## §5.1

### Lemmas 5.1 and 5.3

Lemma 5.1 gives the count in a ball for any intermediate subgroup in (5.1) as the total divided by the subgroup index, with error O(Y^Θ₀). Lemma 5.3 gives the corresponding formula for the weighted sum over the two-factor family, with error O(T^Θ K). Neither asymptotic is stated separately in this generality in the formalization.

For the application of Lemma 5.1 to Lemma 5.2, the Lean proof counts in Y ≤ ‖g‖² < 2Y, once modulo the central signs. The intermediate subgroup S in the spin group must contain −I so that membership in a coset is independent of the choice of lift. Write N for the total, N(aS) for the count in the coset aS and h for the index of S. The proof of the annular estimate gives ∣N(aS)−N/h∣ ≪ Y^(δ−ε/11), uniformly in the level, subgroup and representative. The row and vector counts in Lemma 5.2 use only the upper bound.

For Lemma 5.3 the Lean proof fixes the first factor and compares the weighted coset sum and the full sum over the second list with their respective smoothed integrals. The sum of the two absolute errors is at most twice spinTestBudget, which accounts for phase variation and crossings of the radial and bend boundaries. The corresponding unweighted comparison supplies the annular estimate above. After cancellation of the ground term the weighted discrepancy is bounded by a constant times Y^(δ−ε/11)K^(10/11), where Y is the second annulus scale and ε is the saving in the smoothing estimates. The proof sums over the first list only after this comparison.

Both comparisons use the principal spin cover at level 4q, where the congruence controls both vectors and rows. Let d be its degree over level one and m its degree over the intermediate quotient. Normalizing each of the two sheet sums by 1/√m gives a ground contribution in the ratio m/d, the reciprocal of the intermediate subgroup index. Conjugating the row stabilizer puts both restrictions in the same left-coset form. Thus the gap on principal covers suffices.

[lemma_5_1](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.lemma_5_1) · [spin_annulus_counts](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_annulus_counts) · [SpinKernel.sharp_annulus](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.SpinKernel.sharp_annulus) · [SpinKernel.sharp_weighted](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.SpinKernel.sharp_weighted) · [spin_smoothed_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_smoothed_bound) · [shell_family_of_regular_counts](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_family_of_regular_counts) · [SpinCoset.lean](SpinCoset.lean) · [spin_periodized_coset](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_periodized_coset) · [spin_move_stabilizer](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_move_stabilizer)

### Correction to the proof of Lemma 5.1, (5.7)–(5.8) · PDF pp. 21–22

<!-- correction -->

The issue is the pointwise comparison following (5.8). Write $c=\gamma_1$. With the translate $\Psi_q(gc)$ on p. 21, the smoothed test on p. 22 has argument $cu^{-1}\gamma v$. The proof requires a neighborhood of the identity for $u,v$ that works for every $c$. Even when $c\gamma=I$, the conjugate $cu^{-1}c^{-1}$ can leave the counting ball.

In spin coordinates take $c$ upper unipotent with upper right entry $4ni$ as in Lemma 2.2. Choose $n$ a multiple of the order of the generator modulo the level, so that $c$ belongs to the subgroup. Take $\gamma=c^{-1}$, $v=I$ and $u=\operatorname{diag}(e^t,e^{-t})$ for arbitrarily small fixed $t>0$. The upper right entry of $cu^{-1}c^{-1}$ is $4ni(e^t-e^{-t})$. For fixed sufficiently large $Y$, the identity satisfies (5.8), whereas the perturbed element leaves the ball as $n$ increases. The coset is the same as for $c=I$, so this does not contradict the count in Lemma 5.1.

The Lean proof periodizes a bump in the chart $g=c^{-1}u$. The test then has argument $u^{-1}(c\gamma)v$. Both perturbations act on the outside of the element being counted, and the neighborhood can be chosen independently of $c$.

[smoothing_conjugation_unbounded](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.smoothing_conjugation_unbounded) · [spin_bump_order_five](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_bump_order_five) · [CosetSmoothing.lean](CosetSmoothing.lean) · [SpinKernel.signed_integral](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.SpinKernel.signed_integral)

### (5.9)–(5.10)

The paper estimates the thin layer in (5.9) by a counting asymptotic and balances the width against the mixing error in (5.10).

For a sharp annulus the Lean proof applies the full-twist count at both radial boundaries. A nested-interval argument selects cap radii with strip mass at most 8√h. A dyadic grid in upper half-space gives the Haar volume bound O(Y²). Each smoothing function contributes a loss of order ε^(−5), so balancing ε against the product loss ε^(−10) retains one eleventh of the mixing saving.

[SpinKernel.sharp_annulus](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.SpinKernel.sharp_annulus)

### Correction to the index bound (5.15) in the proof of Lemma 5.2 · PDF p. 23

<!-- correction -->

Equation (5.14) defines the stabilizer by $\gamma v_0\equiv v_0\pmod q$. Its index equals the number of vectors in the orbit. Thus the assertion $[\Gamma:\widetilde\Gamma(q)]\asymp q^2$ in (5.15) already fails along the primes. The estimate in question is an intermediate bound in the proof of Lemma 5.2, distinct from the conclusion (5.12).

For $p\ge 5$ prime, the Lean proof counts $p^2-1$ nonzero cone vectors with last coordinate zero and $p(p-1+r)$ in each of the other $p-1$ slices, where $r$ counts the square roots of $-1$ modulo $p$. The index is therefore $(p-1)(p+1)^2$ for $p\equiv1\pmod4$ and $(p-1)(p^2+1)$ for $p\equiv3\pmod4$. Counting lines divides each answer by $p-1$.

The Lean proof uses the exact orbit index in the main term of (6.6). For the errors it bounds the number of vector classes by $q^4$ at general level $q$. Summing over moduli and numerators gives $Q_0^6$ in place of $Q_0^4$, which still permits a power saving.

[vector_orbit_card](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.vector_orbit_card)

### Lemma 5.2, (5.13)–(5.16)

Lemma 5.2 bounds the count in (5.12) by O(T^δ/q^η₀) for every 1 ≤ q < N. For small moduli the paper combines (5.15) with a count of the cosets satisfying one coordinate congruence.

For the two lists selected on each sufficiently large shell, of sizes at most A₁ and A₂, the Lean proof gives the bound 64A₁A₂/q^α with α > 0. No distribution hypothesis remains in this statement. The intermediate estimate WordShell.modular_count assumes a bound on the number of second factors giving each vector modulo small q and a bound on the number of first factors giving each row modulo an auxiliary prime. The auxiliary scale Z must satisfy q^α ≤ Z. The proof of the shell estimate supplies both bounds from the annular count and applies the result for q up to the bend bound ⌈JT⌉ used in §8. This suffices because the moduli in the divisor sums there are bounded by the bends.

The Lean proof bounds the proportion of the vector orbit in the prescribed slice. Along a quadratic shear, three visits to the slice give a divisibility condition on a Vandermonde determinant. If every direction admitted three visits in a segment of length L, primitivity would imply q ≤ 8L¹². For 8L¹² < q at least one direction therefore has at most two visits. Averaging over the orbit gives the bound 32q^(−1/12), also for composite q.

At a prime p the sum of errors in a slice is O(p²E), where E is the error per coset. A saving of 1/p thus requires p³E to be bounded by the total mass. At general q the proof allows q⁴E for the sum of errors, with a corresponding change to the threshold in (5.16).

[lemma_5_2](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.lemma_5_2) · [small_orbit_count](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.small_orbit_count) · [WordShell.modular_count](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.modular_count) · [SpinList.vector_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.SpinList.vector_bound) · [SpinList.row_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.SpinList.row_bound) · [shell_family_of_word_counts](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_family_of_word_counts)

### (5.18)–(5.21)

The paper uses the effective Nullstellensatz and Hermann’s height bound to lift the congruence to an equality with a common integral normal.

Since the conditions are linear, the Lean proof subtracts a fixed row from every row. The primitive modular normal implies that q divides every determinant formed from four differences. For entries of the original rows bounded in absolute value by H, these determinants have absolute value at most 24(2H)⁴. If q exceeds this bound, all vanish. A nonzero rational kernel vector, after clearing denominators and dividing by the common divisor, gives a primitive integral normal.

[common_primitive_normal](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.common_primitive_normal)

### Lemma 5.2, after (5.21)

After (5.21) the paper chooses a smaller prime q₀ for which v∗ is nonzero modulo q₀ and applies the small-modulus argument again. The lifting argument imposes no Descartes equation on v∗.

The Lean proof chooses a primitive integral normal, so its reduction is nonzero at every prime. For p ≥ 5 the affine slice of the dual row quadric has at most 2p² points, while the reversed row orbit has at least p³/16 points. Dividing these two bounds gives the proportion at most 32/p without a cone condition on the normal.

[card_quadric_slice_le](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.card_quadric_slice_le) · [spinRowOrbit_card_lower](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spinRowOrbit_card_lower)

### Correction to the proof of Lemma 5.3, (5.22) · PDF pp. 26–27

<!-- correction -->

The decomposition on p. 26 is correct. If $\gamma_1\gamma_2=\gamma_0h$ with $h\in\widetilde\Gamma(q)$, then $\gamma_2=\gamma_1^{-1}\gamma_0h$. On p. 27 the ranges (1) and (2) use $\gamma_1\gamma_0^{-1}h$ for both the annulus and the bend. This expression need not equal either the second factor or the full product.

With $F_q$ as in (5.5), the full-product test $f$ displayed on p. 27 gives $F_q(\gamma_0^{-1},e)$, since its argument must be $\gamma_0h$. If the test is instead written as a function of the second factor, the evaluation point is $(\gamma_0^{-1}\gamma_1,e)$. The printed point $(\gamma_1\gamma_0^{-1},e)$ does not give the required expression in general.

The Lean proof applies the $T_2$ annulus to $\gamma_2$ and evaluates the bend and phase on $\gamma_1\gamma_2$, as prescribed by (3.3). The correction concerns the substitution in the proof of (5.22). It does not change the coset condition in the statement.

[smoothing_coset_order](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.smoothing_coset_order) · [spin_right_coset](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_right_coset) · [SpinKernel.sharp_weighted](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.SpinKernel.sharp_weighted)

### Lemma 5.3

On p. 27 the paper uses the thresholds (T/100)(1−10η) and (T/100)(1+10η) in ranges (1) and (2). Even in the interior of the annulus, the layer ∣a−T/100∣ ≤ 10ηT/100 therefore falls in range (3). The paper invokes (5.9) for this range. That estimate counts points near the radial boundaries of the annulus and gives no bound for points in the bend layer away from those boundaries.

To estimate this additional boundary contribution the Lean proof approximates gXg* by its leading rank-one term, covers the two spheres by separated caps and counts cells meeting the bend boundary. For cap radius Y^(−α) the accumulated counting error is O(Y^(θ+6α)). Taking 7α ≤ δ−θ bounds this by O(Y^(δ−α)).

[spin_bend_band_count](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_bend_band_count)

### Lemma 5.4, (5.23)

Lemma 5.4 states (5.23) for x,y of order X and sketches a partition into spherical caps.

The Lean proof establishes the lower bound on an interior rectangle where the spatial weight equals one. Disjoint sectors about the parabolic direction (1,0,1,0) capture a fixed fraction of the mass in radial intervals of width comparable to Y₂/K. For an admissible label the separated leading term is nonnegative on the remaining primitive pairs, so restricting its sum to the rectangle gives a lower bound. The signed error in (6.6) is estimated on the whole box.

[spin_inner_window](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.spin_inner_window) · [shell_family_of_word_counts](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_family_of_word_counts) · [BoxEnsemble.compare](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.BoxEnsemble.compare)

## §5.2

### Correction to the bound in Lemma 5.5, (5.26) · PDF pp. 28–29

<!-- correction -->

Lemma 5.5 states $|S_f|\le q_0^{-1/2}$ for every $q_0\ge1$. The argument on p. 29 treats odd moduli. In that case (5.29) gives $|S_f|\le\sqrt{\gcd(a^2,q_0)}/q_0\le q_0^{-1/2}$. The constant one does not extend to all even moduli.

In (5.25) take $q_0=2$, $r=1$, $n=A$ and $m=C$. The mixed term vanishes modulo two, and $x^2\equiv x\pmod2$ cancels each diagonal term against the corresponding linear term. All four summands equal one. The normalized sum is $1$, exceeding $1/\sqrt2$.

The Lean proof bounds the kernel of the polar form and obtains $|S_f|^2\le 2/q_0$ for primitive forms. Equality holds in this example. After doubling the first variable the corresponding bound is $8/q_0$ for the squared modulus. Both estimates retain the power saving needed in (7.6).

[complete_two_matched](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.complete_two_matched) · [QuadraticSums.lean](QuadraticSums.lean)

### (5.27)–(5.30)

The paper evaluates two Gauss sums at odd prime powers after choosing an invertible diagonal coefficient. Both diagonal coefficients of a primitive form can vanish modulo the prime, as for 5x²+8xy+5y² modulo five.

The Lean proof translates by the columns of the adjugate. For g = gcd(q₀,AC−B²), a nonzero sum requires g to divide both Cn−Bm and Am−Bn. Finite orthogonality then gives the phase involving the inverse of the unit parameter, including when the quadratic matrix is singular modulo q₀. At the prime two, let c = 2^(j+1) be the outer modulus and q₀ ∣ c the inner modulus. The paired sum lifts to a weighted Kloosterman sum modulo 4c with a weight depending on the residue modulo eight.

[PolarSupport.lean](PolarSupport.lean) · [paired_reduction](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.paired_reduction) · [pairedAt_dyadic_power](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.pairedAt_dyadic_power)

### Lemma 5.7, (5.31)

The paper applies the elementary three-quarter-power bound for Kloosterman sums and states (5.31) for composite q without an additional power of q.

The Lean proof uses fourth moments at primes and stationary phase at higher odd prime powers. Multiplying the local bounds introduces a constant for each distinct prime divisor of q. Their product is O_ε(q^ε), and the minor-arc parameters allow for this factor.

[frame_correlation_fourth](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.frame_correlation_fourth)

### (5.29), (5.32), (5.34) · PDF pp. 30–32

In (5.32) and (5.34) the factor 2 in Cn ≡ 2Bm modulo gcd(a²,q₀) is a misprint. Equation (5.29) and the calculation immediately before (5.38) use Cn ≡ Bm. Correcting the indicator leaves the conclusions (5.31) and (5.33) unchanged.

The Lean proof derives the conditions Cn ≡ Bm and Am ≡ Bn by translation along the adjugate columns. For Q = 5x²+8xy+5y², q = q₀ = 3, u₀ = 1 and frequencies (1,2) and (4,2), the paired sum is 2/3 although the printed indicator vanishes.

[paired_support_three](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.paired_support_three) · [PolarSupport.lean](PolarSupport.lean)

### Lemma 5.9 · PDF pp. 32–33

In the prime-power argument of Lemma 5.9 the paper replaces the unit sum modulo q by q/q₀ copies of the unit sum modulo q₀. For q = pʲ and q₀ = pᵏ this holds when 1 ≤ k ≤ j. In general the fibre size is φ(q)/φ(q₀). For q = 3 and q₀ = 1 there are two lifts.

For the reduction q₀ = q/gcd(q,u²) in (7.3), the local modulus at p is 1 whenever pʲ ∥ q and pʲ divides u². The other prime factors of q₀ may remain. The Lean proof treats this case separately. The inner phases are then trivial and the outer sum over units is a Ramanujan sum.

[unit_fibre_three](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.unit_fibre_three) · [UnitConductor.lean](UnitConductor.lean)

### (5.33)–(5.39)

The paper partitions the primes dividing q₀ according to the congruence (5.35). On one set it bounds the local gcd by p^(j/2). On the other it deduces divisibility of the difference D of the two dual values from (5.38).

The Lean proof combines the prime-power bounds by the Chinese remainder theorem while retaining gcd(q₀,D) in the fourth-power estimate. For D ≠ 0 this gcd is at most ∣D∣. Taking fourth roots, using ∣D∣^(1/4) ≤ ∣D∣^(1/2) and bounding the product of the local constants gives an upper bound proportional to (q/q₀)⁵ gcd(a²,q₀) q^(−9/8) ∣D∣^(1/2), as in (5.33). When D = 0 the proof uses the collision estimate (5.47).

[minor_equal_bend_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_equal_bend_bound) · [large_dual_modulus_sum](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.large_dual_modulus_sum)

### Correction to the proofs of Lemmas 5.10–5.11, (5.42)–(5.44) · PDF pp. 34–35

<!-- correction -->

For $Q(x,y)=Ax^2+2Bxy+Cy^2$, the determinant is $AC-B^2=a^2$ and the discriminant is $-4a^2$. The identities in (5.42) are correct. In the next display, the term $4a^2g^2/C$ should be $a^2g^2/C$, since $C Q(g,i)=(Ci+Bg)^2+a^2g^2$. This changes only the constant in the bound for $g$.

Lemma 5.11 calls $-4a^2$ the determinant. With the convention of Lemma 5.10 it is the discriminant. A unimodular substitution preserves the determinant, so the transformed form satisfies $z_1C-B^2=a^2$. The congruence in (5.44) should therefore read $B^2\equiv-a^2\pmod{z_1}$. For example, $5x^2+8xy+5y^2$ has $z_1=5$, $B=4$ and $a=3$. Here $B^2\equiv1\pmod5$, whereas $-4a^2\equiv4\pmod5$.

The Lean proof uses the number of roots as an upper bound. Equality need not hold, since a root can yield an imprimitive form. For example, $a=z_1=2$ and $B=0$ give $2x^2+2y^2$. The upper bound suffices for (5.43).

[determinant_normalization](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.determinant_normalization) · [collision_primitive_representation_normal_form](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.collision_primitive_representation_normal_form)

### Lemmas 5.12–5.13

The paper sums over divisors d₁ of d satisfying d ∣ d₁² and then over divisors of d₁.

The Lean proof takes r = ∏_{pʲ ∥ d} p^⌈j/2⌉. For the primitive linear form L of Lemma 5.12, d ∣ L² is equivalent to r ∣ L. Counting the fibres of this single congruence and using r ≥ √d gives at most M²/√d + 2M + 1 solutions in [0,M)².

[collision_quadratic_box_count](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.collision_quadratic_box_count)

### Proposition 5.14

The paper counts equivalence classes, forms within a class and vectors representing a fixed value separately.

The Lean proof counts pairs consisting of a form and a representing vector. For a nonzero vector, division by its coordinate gcd reduces the represented value by the square of that gcd. Completing the primitive vector to a unimodular basis and reducing the middle coefficient gives the normal form of Lemma 5.11. The bounded changes of basis recover both the form and the vector, so no additional representation multiplicity enters the estimate. A positive-definite form represents zero only at the origin.

[CollisionClass.lean](CollisionClass.lean) · [collision_prop_5_14_indexed](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.collision_prop_5_14_indexed)

### (5.47), (9.12)

In (3.3) a product may have several factorizations. The class count in §5.2 is a count of distinct forms, whereas the sum in (9.12) includes each occurrence.

The Lean proof first bounds the number of occurrences of one form. The bend and coefficients determine the ordered Descartes vector. For each fixed first factor, pairing with four null vectors bounds the number of second factors giving that vector. The estimate for distinct forms is therefore multiplied by this bound and the number of first factors. The smaller factor scale in (3.2) is chosen to allow for this multiplicity.

[collision_prop_5_14_indexed](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.collision_prop_5_14_indexed) · [WordShell.collision_count](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.collision_count)

## §6

### (6.6)

In (6.6) the paper uses (5.15) when summing the errors from Lemma 5.3 and obtains a factor Q₀⁴.

The Lean proof uses at most q⁴ vector classes and q numerators at level q, giving at most Q₀⁶ after summation over q < Q₀. This change still permits a power saving. At the paper’s scales Q₀ = T^((δ−Θ₁)/20) and K₀ = Q₀², the relative error factor T^(Θ₁−δ)K₀²Q₀⁶ equals T^((Θ₁−δ)/2). The choices in §3 also allow for the losses in the minor-arc estimates.

[coset_discrepancy_le](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.coset_discrepancy_le)

### (6.6)–(6.8)

The paper extends the denominator sum to infinity and uses the Euler product for the singular series 𝔖(n) in (6.8). The formalization does not define this infinite product.

The Lean proof compares the finite sum over q < Q₀, denoted by coordinateSeries, with the orbit density modulo Q₀!, a multiple of every denominator below the cutoff. The Ramanujan divisor identity gives a finite product whose factor through pᵏ is pᵏ times the fraction of the orbit in the prescribed slice modulo pᵏ.

The product also includes divisors of Q₀! at least Q₀. Weighting their coefficients by the square roots of the divisors bounds the discrepancy by O_ε(n^ε Q₀^(−1/2)). This estimate transfers the lower bound for the product to the truncated sum in (6.6).

[coordinateSeries_approx](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.coordinateSeries_approx) · [local_shell_estimates](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.local_shell_estimates)

### Theorem 6.1, after (6.8) · PDF p. 39

The strict inequality for the tent transform after (6.8) is a misprint. The global bound is t̂ ≥ 0. At every nonzero integer y the transform (sin(πy)/(πy))² vanishes. The bound 2/5 on ∣y∣ < 1/2 holds.

The linked calculation checks the zero at y = 1. The proof of (6.7) uses nonnegativity outside the central interval. For 0 < ∣y∣ ≤ 1/2, concavity gives ∣sin(πy)/(πy)∣ ≥ 2/π > 7/11, and (7/11)² > 2/5. The value at zero is one. Thus the strict lower bound holds on the closed interval. Summing over primitive pairs in (6.7) uses the weaker consequence 1/4.

[tent_transform_zero](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.tent_transform_zero) · [realKernel_gt_two_fifths](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.realKernel_gt_two_fifths) · [realKernel_nonneg](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.realKernel_nonneg)

### Theorems 6.1–6.2

Theorem 6.1 gives the pointwise lower bound M_N(n) ≫ 𝔖(n)T^(δ−1) for N/2 < n < N. Theorem 6.2 transfers it to M_Nᵁ outside an exceptional set of size O(N^(1−η)).

In the normalization of §3 let N = 2ᵏ be the left endpoint of the shell and R = N^η. For each fixed label and residue class modulo 24, the Lean proof gives M_N(n) ≥ 2−1/R for admissible N < n < 2N. The product of the finite local factor and the real contribution is at least 2. Summing the coset errors over the primitive spatial pairs costs at most 1/R at each n.

The sum of ∣M_N(n)−M_Nᵁ(n)∣ on this shell is at most 76N/R. Since 2−1/R ≥ 1, each n with M_Nᵁ(n) < 1/2 contributes at least 1/2. There are at most 152N/R such n. The proof of Theorem 1.2 uses the summed shortfall and transfer bounds directly.

In Theorem 6.1 the paper reindexes the orbit by (2.9) for primitive pairs. The Möbius tail in Theorem 6.2 includes nonprimitive pairs, for which the reindexing need not hold. For (−1,2,3,2) and two even inputs, the shifted value is odd while every fourth bend is even.

The Lean proof applies the coordinate lower bound only to primitive pairs. The tail requires an upper bound for all pairs. Away from the exceptional primes a Descartes involution exchanges the shifted value with a coordinate on the full primitive cone. At 2 and 3 the proof estimates the sum on the orbit itself.

[theorem_6_1](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.theorem_6_1) · [theorem_6_2](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.theorem_6_2) · [local_shell_estimates](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.local_shell_estimates) · [BoxEnsemble.compare](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.BoxEnsemble.compare) · [BoxEnsemble.transfers](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.BoxEnsemble.transfers) · [shell_estimate_at](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_estimate_at) · [analytic_estimate_at](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.analytic_estimate_at)

## §7

### (7.2)–(7.5)

The paper gives both substitutions in (7.2)–(7.5) and carries out the calculation for even u. For odd u the substitution doubles the first variable.

Doubling can destroy primitivity. For (2,−1,3,2) it sends x²+4y² to 4x²+4y². Modulo 2 the zero frequency has two preimages. The Lean proof expands in the original primitive form and sums over the preimages of each frequency under doubling. There are at most two per frequency and hence at most four terms for a pair of sums, uniformly in the modulus.

[minor_dilation_witness](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_dilation_witness) · [minorPreimages_card](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minorPreimages_card)

### Proposition 7.2, (7.8)

Proposition 7.2 gives the bound O(u/(√c ∣β∣ T)) in (7.6), writing c for the denominator. The paper refers to the preceding notation and uses stationary phase in (7.8) to bound the quadratic integral uniformly in the linear frequencies.

The Lean statement requires β ≠ 0, ∣β∣TXc ≤ 1, uc² ≤ X and T/100 ≤ ∣a∣. It assumes a primitive form with AC−B² = a² and bounds the coefficients in units of T. The choices UQ₀² ≤ X and M ≥ TX give the two inequalities involving c on the small arcs, and the bend cutoff gives the lower bound on ∣a∣. The point β = 0 may be omitted in the integral.

For a smooth compactly supported amplitude χ and a nonsingular symmetric Hessian H, the Lean proof obtains the bound ‖χ̂‖₁/√∣det H∣. Squaring the integral and translating by h leaves a modulation by Hh. Plancherel bounds the resulting overlap, and the substitution h ↦ Hh contributes 1/∣det H∣ before taking square roots. The linear term contributes only a factor of modulus one, giving the uniformity required in (7.6).

[minor_small_arc_estimate](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_small_arc_estimate) · [Fresnel.lean](Fresnel.lean)

### (7.7)

The paper uses the phase gradient to restrict the frequency sum to (7.7) and treats the remaining contribution as negligible.

The Lean proof bounds the sum over all omitted frequencies by integration by parts in the frequency direction. The choice uq² ≤ X in the small-denominator range gives sufficient frequency spacing to sum the two-dimensional tail. Farey separation isolates one tent on each small arc. Its error multiplier contributes a factor ∣β∣ that cancels the singular factor in (7.6) near β = 0.

[minor_completed_box_error](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_completed_box_error)

### Theorem 7.3

The paper bounds each of the integrals (3.22) and (3.23) by O(N T^(2(δ−1)) N^(−η)). The Lean proof combines them in the contribution from q < Q₀.

For the normalized sum on a shell with N = 2ᵏ, put R = N^η. The small-arc estimate in WordShell.energy_of_ranges bounds this contribution by 2πQ₀(sVU²C/T)²/w, where s is the common word weight, V the number of retained pairs of words, w the tent width and C the small-arc constant. The scales chosen for all three ranges make this at most N/(3R) on every sufficiently large shell.

[theorem_7_3](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.theorem_7_3) · [small_arc_energy](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.small_arc_energy) · [WordShell.small_arc_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.small_arc_bound) · [WordShell.energy_of_ranges](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.energy_of_ranges) · [shell_scale_selection](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_scale_selection)

## §8

### Lemma 8.1

For Q < X the paper bounds the integrals in (8.4) separately for equal and unequal bends. The proof restricts each of the four frequency coordinates to O(u) by (7.7).

The Lean proof first sums over reduced numerators at a fixed denominator c and offset β, for an arbitrary finite frequency set. It then uses the box [−Ju,Ju]² for each frequency pair, where J bounds the scaled coefficients, and estimates the omitted terms separately. The bound retains c^ε from the paired complete sums. Since c < L ≤ X and X grows polynomially in T, the factor c^ε can be absorbed by allowing a small power of T in the estimate. The integration over β and the summation over denominators are separate steps.

[medium_poisson_square_le](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.medium_poisson_square_le) · [WordShell.medium_integral](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.medium_integral) · [WordShell.medium_arc](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.medium_arc)

### Propositions 8.2–8.4

The paper treats equal bends, unequal bends with large common divisor, and unequal bends with small common divisor separately. In the last case it decomposes the divisors into pairwise coprime factors.

The Lean proof keeps the three cases. For unequal bends a and b, put d = ∣a−b∣. Comparing valuations gives

gcd(q,a) gcd(q,b) gcd(q,d) ∣ gcd(a,b)² gcd(q,abd).

For fixed a and b this reduces the sum over q to a divisor sum in abd with the common-divisor factor isolated. The same estimate applies in Proposition 9.2. The integral includes β = 0 and the estimate allows an incomplete final dyadic block.

The formalization has no separate statements of Propositions 8.2, 8.3 and 8.4. The estimates for the three cases enter the bound for a dyadic block through the sum over the second bend. The resulting expression, mediumBlockCost, includes the Fourier tail.

[medium_small_common](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.medium_small_common) · [medium_partner_sum](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.medium_partner_sum) · [WordShell.medium_range](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.medium_range)

### Theorem 8.5

The paper gives I_Q ≪ N T^(2(δ−1)) N^(−η) for Q₀ ≤ Q < X. The Lean statement bounds the sum over Q₀ ≤ c < L for the selected shell. The construction in shell_scale_selection takes L = ⌊X/T^ε⌋ to control the frequency tail. The statement of theorem_8_5 refers to the field L of ShellRanges and leaves its value implicit.

WordShell.medium_range gives an upper bound nB provided L ≤ 2ⁿQ₀ and mediumBlockCost ≤ B for each block. The proof of the shell estimate supplies the residue counts from Lemma 5.2. The common choice of scales gives the block bound and nB ≤ N/(3R) for the normalized sum.

[theorem_8_5](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.theorem_8_5) · [WordShell.medium_range](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.medium_range) · [shell_medium_cost](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_medium_cost) · [shell_scale_selection](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_scale_selection) · [shell_family_of_word_counts](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_family_of_word_counts)

## §9

### Lemma 9.1, (9.1)–(9.6)

The paper completes the incomplete spatial sums by finite Fourier expansion modulo q₀ and restricts the frequencies to a neighborhood of zero.

The Lean proof uses the Poisson formula of §7 over all integer frequencies, including both signs. For denominators Q ≤ c < 2Q it takes a box of radius M satisfying M ≥ uJ and XM ≥ 2YuQ, where u is the Möbius divisor and Y = T^ε. For a cutoff supported in the ball of radius R, the proof chooses J so that 4R(4∣A∣+4∣B∣+∣C∣) ≤ JT for every form Ax²+2Bxy+Cy² in the sum. Thus M ≥ Yuc/X throughout the block. The enlargement permits summation of the integration-by-parts remainder over the Farey arcs.

[large_poisson_square_le](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.large_poisson_square_le) · [WordShell.large_divisor_arc](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.large_divisor_arc) · [minor_farey_tail](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_farey_tail)

### (9.4) · PDF p. 48

The sign of the real phase in (9.4) is a misprint. The modular phase contains r(a′−a), whereas the real phase contains β(a−a′). Conjugating the second factor in (9.3) gives e(−aβ)e(a′β) = e(β(a′−a)).

The Lean proof uses a′−a in both phases, as in (8.2). This restores the identity before taking absolute values. The subsequent bounds are independent of this sign. For β = 1/4 and a′−a = 1 the two real phases are i and −i. The Lean proof checks that they differ and derives the sign by expanding the square.

[minor_phase_sign_witness](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_phase_sign_witness) · [minor_square_open](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_square_open)

### Propositions 9.2–9.4

The paper applies (5.31) for unequal bends, (5.33) for equal bends with unequal dual values, and (5.47) for collisions. The Lean proof uses the divisor sum from §8 in the first case. In the other two it accounts for the doubling in §7 before comparing dual values.

Set s = 1 for even u and s = 2 for odd u. For Q(x,y) = Ax²+2Bxy+Cy² the dual of the scaled form Q(sx,y) at (n,m) is Cn²−2Bsnm+As²m² = Q(sm,−n). Write D = Q′(sm′,−n′)−Q(sm,−n) and let Δ be the corresponding difference at the modular preimages. Then D ≡ s²Δ modulo q₀, so gcd(q₀,Δ) divides D even when s is not a unit. For D ≠ 0 this gives the bound by ∣D∣ in (5.33). For D = 0 the integer map (n,m) ↦ (sm,−n) is injective, so passing to these vectors preserves the collision count.

For denominator c and g = gcd(u²,c), the inequality gφ(c) ≤ cφ(g) and the identity ∑_{g ∣ u²} φ(g) = u² bound the sum over conductors by the factor u².

The formalization has no separate statements of Propositions 9.2, 9.3 and 9.4. The three estimates bound a single sum over ordered pairs of words and frequencies. The bound for collisions includes the multiplicity of the second factor. After summation over a dyadic block, the resulting estimate for each Möbius divisor includes the Fourier tail in largeDivisorCost.

[WordShell.large_budget](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.large_budget) · [WordShell.spin_fibre](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.spin_fibre) · [largeDualValue](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.largeDualValue) · [minor_equal_bend_bound](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.minor_equal_bend_bound) · [large_equal_bend_modulus_sum](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.large_equal_bend_modulus_sum)

### Theorem 9.5

The paper gives I_Q ≪ N T^(2(δ−1)) N^(−η) for X ≤ Q < M. The Lean statement sums over L ≤ c ≤ M. The construction takes L = ⌊X/T^ε⌋ and M = ⌈TX⌉, so the large range also includes the denominators from L up to X. The statement of theorem_9_5 uses the fields L and M of ShellRanges. It does not assert either formula.

For M+1 ≤ 2ⁿL, WordShell.large_range bounds the normalized integral by ns²U²E, provided largeDivisorCost ≤ E for every block and divisor u < U. The frequency radius may depend on both. With s the word weight and R = N^η as in the note on Theorem 7.3, the common choice of scales gives ns²U²E ≤ N/(3R). Adding the three bounds gives N/R = N^(1−η), as required for the minor term in the exceptional-set estimate.

[theorem_9_5](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.theorem_9_5) · [WordShell.large_range](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.large_range) · [shell_large_cost](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_large_cost) · [shell_scale_selection](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_scale_selection) · [WordShell.energy_of_ranges](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.WordShell.energy_of_ranges) · [shell_family_of_word_counts](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.shell_family_of_word_counts)

## Appendix A

### Theorem A.1

Varjú invokes Selberg’s gap and Brooks’s comparison to obtain expansion in the two arithmetic subgroups.

The Lean proof establishes Selberg’s 3/16 bound in Rayleigh form at principal levels divisible by four. If the spectral infimum on mean-zero functions were below 3/16, compactness would give a minimizing eigenfunction. For the off-diagonal terms of the Poincaré pairing, the proof uses the Weil–Estermann bound ∣S(a,b;c)∣ ≤ τ(c)√gcd(a,b,c)√c, where τ(c) counts the positive divisors of c. PaperLib supplies this estimate in Int.norm_kloostermanSum_le_card_divisors. It gives holomorphy of the Kloosterman series for Re(w) > 3/4, so the residue at the proposed exceptional parameter must vanish. A nonzero Fourier mode gives a nonvanishing Bessel pairing, contradicting this vanishing.

For the comparison with the finite quotients the Lean proof splits a function into its even and odd parts under −I. On the odd part the energy is at least 1/8 of the squared norm. For the even part the smooth lift gives a lower bound (5/288)c on the energy per unit squared norm from a spectral gap c. The cusp cutoff contributes an error of at most 288/L in this bound. Taking L = max(1,576/((5/288)c)) absorbs this error into half the lower bound. For c = 3/16 this gives L = 884736/5.

The proof applies the comparison to the 3/16 bound just established. Induction at level 4q and descent to q give a uniform gap for both subgroups. To obtain the numerical exponent in Theorem 1.2 the proof uses explicit bounds for the modular generators and six explicit coset representatives for the real arithmetic subgroup. For each representative and each modular generator the resulting cocycle has word length at most two. The bounded product in Lemma A.3 then gives a Dirichlet gap of at least 3^(−220).

[norm_stdKloostermanSum_le_card_divisors](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.norm_stdKloostermanSum_le_card_divisors) · [differentiableOn_kloostermanSeries_unconditional](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.differentiableOn_kloostermanSeries_unconditional) · [selberg_hasCongruenceSpectralGap](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.selberg_hasCongruenceSpectralGap) · [sl2_congruence_dirichlet_gap_explicit](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.sl2_congruence_dirichlet_gap_explicit) · [varjuReal_congruence_gap_explicit](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varjuReal_congruence_gap_explicit) · [varju_cocycle_word_le_two](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_cocycle_word_le_two) · [varju_theorem_A1_effective](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_theorem_A1_effective) · [varjuExplicitGap](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varjuExplicitGap)

### Lemma A.2

Varjú applies the Markov operator to an eigenfunction and telescopes along a product of k subgroup elements.

The Lean proof takes an arbitrary real function of mean zero and divides the sum of squared generator differences by 2∣S∣. Centering on translates and telescoping gives the lower bound minᵢ((∣S ∩ Gᵢ∣/∣S∣) gapᵢ)/(2k²), with the same factor as in Lemma A.2. The energy inequality remains meaningful for a trivial quotient, where there is no second eigenvalue. When generators coincide after reduction the proof counts distinct images, so ∣S∣ ≤ 12.

[gap_of_bounded_product](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.gap_of_bounded_product)

### Lemma A.3 · PDF p. 60

For q = ∏ₖ pₖ^(mₖ), the paper places gᵢ⁽ᵏ⁾ and hᵢ⁽ᵏ⁾ in Γ₁/Γ₁(q) and Γ₂/Γ₂(q), respectively, and compares their product with x modulo pₖ^(mₖ). The next sentence prints Γ₁/Γ₁(pᵐ) and Γ₂/Γ₂(pᵐ) for the assembled factors gᵢ and hᵢ. Here pᵐ must be read as q, since each assembled factor must satisfy the prescribed congruences for every k.

The Lean proof first takes the local factors in the images modulo pₖ^(mₖ) and lifts each position to level q by the Chinese remainder theorem. To isolate a unipotent generator at one prime power, it chooses its exponent to be one there and zero at all other prime powers. The central sign requires a separate argument because its order is two. At odd levels the real subgroup supplies −I by (U(−1)L(1)U(−1))² = −I. Conjugation gives the same identity in the second subgroup. Cancelling the odd components of the global sign leaves it at the even prime power, if present.

[varju_lemma_A3](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_lemma_A3) · [varju_crt_gaussian_signed](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_crt_gaussian_signed) · [orderedSubgroupProduct_crt_iff](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.orderedSubgroupProduct_crt_iff)

### (A.5) · PDF pp. 53–54, 56

The generating set for Γ̄ on p. 53 includes both signs. On p. 54 Varjú defines Γ₁ using γ₁ = U(4) and γ₂ = L(1) without signs, but the spectral-gap estimate on the same page uses {±γ₁^±1, ±γ₂^±1} for Γ₁/Γ₁(q). The Lean proof follows the latter convention and establishes (A.5) for the signed group. It consists of all matrices in SL₂(ℤ) whose upper right entry is divisible by four.

The distinction is the central sign. Modulo four, U(4) is the identity and L(1) is lower unipotent. Every unsigned word therefore has diagonal entries congruent to 1, so it cannot equal −I. Adjoining −I gives the signed group.

Both uses of (A.5) in Lemma A.4 are unaffected. At odd prime powers, four is a unit and the unsigned generators already give all elementary shears. At the prime two, a matrix congruent to I modulo four in the signed group must belong to the unsigned subgroup, since its negative has diagonal entries congruent to 3.

[varju_unsigned_omits_center](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_unsigned_omits_center) · [varjuRealGenerated_eq_congruence](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varjuRealGenerated_eq_congruence)

### Lemma A.4, (A.6)

For p ≥ 5 Varjú writes each residue as a sum of at most four unit squares, constructs the elementary matrices using (A.6), and obtains 72 alternating pairs from the fact that the matrices with a unit lower left entry form more than half the group.

For the zero residue the Lean proof represents p by four squares. A nonzero summand is a unit modulo p and can be varied in the Hensel step. Combining adjacent real factors at the joins of the four words gives at most nine pairs for an imaginary lower unipotent, ten for a general lower unipotent and twelve for an upper unipotent. Thus the upper, lower and upper factors of a matrix with a unit pivot fit in Varjú’s 36 pairs.

To count these matrices the proof uses five translates of a lower row. Each maximal ideal obstructs a unit pivot for at most one translate. There are at most two maximal ideals, so at least three translates succeed. Double counting gives a proportion of at least 3/5 in both the split and inert cases. If U is the unit-pivot set, U and gU⁻¹ intersect for every g. Thus every g is a product of two elements of U, giving at most 72 pairs. The common bound over all primes remains 10¹³.

[varju_imaginary_lower_word](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_imaginary_lower_word) · [varju_lower_word](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_lower_word) · [varju_upper_word](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_upper_word) · [varju_large_prime_word](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_large_prime_word)

### Clarification of the proof of Lemma A.4 · PDF pp. 57–58

<!-- clarification -->

The induction statement on p. 57 requires the three factors to be congruent to the identity modulo $4$. The construction gives more. At $m=7$ all three factors are the identity. At every step $m\ge8$, the correction $X$ to each factor is divisible by $2^{m-4}$, hence by $16$. Thus each factor $h$ remains congruent to the identity modulo $16$.

The Lean proof records this invariant explicitly. In the expansion $\det(h+X)=\det h+\operatorname{tr}(\operatorname{adj}(h)X)+\det X$, the middle term agrees with $\operatorname{tr}X$ modulo $2^m$, and $\det X$ is divisible by $2^{2m-8}$. Since $\operatorname{tr}X\equiv0\pmod{2^m}$, the determinant remains one modulo $2^m$.

Congruence modulo $4$ alone would not justify this step. At $m=8$, take $h=\left(\begin{smallmatrix}1&4\\0&1\end{smallmatrix}\right)$ and $X=32\left(\begin{smallmatrix}-4&0\\3&4\end{smallmatrix}\right)$. Then $\det(h+X)\equiv129\pmod{256}$. This $h$ cannot occur in the construction, so the example does not contradict the induction or Lemma A.4.

[dyadic_induction_checks](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.dyadic_induction_checks) · [varju_kernel_dyadic_pairs](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_kernel_dyadic_pairs) · [VarjuThree.lean](VarjuThree.lean) · [dyadic_gaussian_corrections](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.dyadic_gaussian_corrections)

### Lemma A.4 · PDF p. 59

The order of SL₂ over ℤ[i]/(128) is 48·64⁶. The printed coefficient 46 is a misprint. Both values are below 10¹³. The ring has 16384 elements and 8192 nonunits, since its unique maximal ideal is generated by 1+i and its residue field has two elements. There are 16384²−8192² possible first columns with a unit entry. For each, one entry of the second column is free and the determinant equation fixes the other. The order is therefore (16384²−8192²)·16384 = 48·64⁶.

The Lean proof checks the numerical identity. The exact column count above is separate. For the quotient the proof uses an upper bound. Allowing either position for a unit in the first row gives at most 2·16384³ matrices. Including the three pairs for the kernel gives 2·16384³ + 3 ≤ 10¹³, so the bound in Lemma A.4 is unchanged.

[VarjuBase.lean](VarjuBase.lean) · [dyadic_induction_checks](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.dyadic_induction_checks) · [varju_base_card_two](../../docs/index.html#Kontorovich.ApollonianLocalGlobal.varju_base_card_two)
