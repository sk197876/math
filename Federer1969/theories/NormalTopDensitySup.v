(** Federer (1969), 4.5.8, pp. 481-482: the heights |Y_{n+1}| on the
    slices.  For phi in D^n(R^n), n = d + 1, and the cutoffs
    beta_j = b_j(Y_{n+1}) Y_{n+1} (f_phi o p), j = 2^k, the functions
      y |-> |f_phi(y)| M<S restricted beta_j,p,y>
        = f_phi(y)^2 ||<S,p,y>||(b_j(Y_{n+1}) |Y_{n+1}|)
    increase with k (NormalTopDensityFibre.v, normal_top_cutoff_doubling)
    and have integrals M(Q restricted g_j) <= K0 (4.3.2 (2), p. 438,
    NormalTopDensityWeight.v); by monotone convergence (2.4.7, p. 84)
    their limit is finite for L^n almost all y.  Hence, for L^n almost
    all y with f_phi(y) <> 0, the integrals ||<S,p,y>||(b_j |Y_{n+1}|)
    are bounded in k.  Supplied proof detail of "gamma(x) =
    <S,p,x>(Y_{n+1})" (step P6'-c of PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  FlatCurrentsUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureUpperIntegralMonotone MeasureUpperIntegralNonnegative
  MeasureUpperIntegralPositivePart MeasureIncreasingConvergence
  TotalExtendedLowerLimit PartialIncreasingLowerLimit
  PartialExtendedOrderLoci ExtendedRealOrderLimit StieltjesContinuityPoints
  SummableIncreasingLimits PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderTopology
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  EuclideanLebesgueDimensions LipschitzUP SmoothTestSpaces
  SmoothTestEvaluation CurrentTestFormProduct CurrentContraction
  CurrentMassSealed MapSliceDefinition MapSliceSliceLaws MapSliceLocalFlat
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopSliceBasic
  NormalTopCoefficient NormalTopForms NormalTopStatement
  NormalTopDensityTests NormalTopSliceNormal NormalTopDensityMass
  NormalTopDensityUpper NormalTopDensityFibre NormalTopDensityWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensitySup.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation Y := (@normal_top_height R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation M0 := (@CurrentMass.value R h2 (n + 1) 0 setT hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).

Variables (S : C n) (hS : lnormal S).
Hypothesis hRad : @normal_top_radon_hypotheses R h2 n S.
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).
Local Notation Uh j y hR := (measure_upper_integral (var 0 (Zy y) hR)
  (real_total_integrand (fun x : UT =>
    (normal_top_slab_cutoff j (set_val x) * `|Y (set_val x)|)%R))).

(** Source for [normal_top_height_upper_laws]: the upper integrals
    ||<S,p,y>||(b_j(Y_{n+1}) |Y_{n+1}|) are nonnegative and increase
    along j = 2^k, Federer 2.4.3, p. 81, and 4.5.8, p. 481 (beta_j
    with values in [0,1], normal_top_cutoff_doubling).  Supporting
    lemma. *)
Lemma normal_top_height_upper_laws y (hR : rep 0 (Zy y)) k :
  (0 <= Uh (2 ^ k) y hR)%E /\ (Uh (2 ^ k) y hR <= Uh (2 ^ k.+1) y hR)%E.
Proof.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU (Zy y) hR)).
split.
  apply: (measure_upper_integral_nonnegative hm).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  exists (normal_top_slab_cutoff (2 ^ k) (set_val x) *
    `|Y (set_val x)|)%:E; split; first exact/real_total_integrand_graph.
  have /andP[hb _] := normal_top_cutoff_range (2 ^ k) (Y (set_val x)).
  by rewrite lee_fin mulr_ge0.
apply: (measure_upper_integral_monotone hm).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)) => x _.
exists (normal_top_slab_cutoff (2 ^ k) (set_val x) * `|Y (set_val x)|)%:E.
exists (normal_top_slab_cutoff (2 ^ k.+1) (set_val x) *
  `|Y (set_val x)|)%:E.
split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
rewrite lee_fin; apply: ler_wpM2r; first exact: normr_ge0.
exact: normal_top_cutoff_doubling.
Qed.

(** Source for [normal_top_density_sup_finite]: the increasing
    functions |f_phi(y)| M<S restricted beta_(2^k),p,y> have integrals
    M(Q restricted g_(2^k)) <= K0, so their limit has a finite
    integral (monotone convergence, Federer 2.4.7, p. 84) and is finite
    for L^n almost all y (2.4.4, p. 82), in the proof of 4.5.8,
    p. 482.  Supplied proof detail. *)
Lemma normal_top_density_sup_finite (phi : DTZ n) :
  measure_almost_everywhere Leb [set y | exists M : R, forall k,
    (`|coef phi y|%:E * M0 (slice (contract0 n (beta phi (2 ^ k).-1) S)
      (hL (beta phi (2 ^ k).-1)) y) <= M%:E)%E].
Proof.
pose f k y := (`|coef phi y|%:E * M0 (slice (contract0 n
  (beta phi (2 ^ k).-1) S) (hL (beta phi (2 ^ k).-1)) y))%E.
have hI k := normal_top_density_mass hS phi (2 ^ k).-1.
have [K0 hK0] := normal_top_density_weight_bound hS hRad phi.
have hA k := measure_almost_everywhere_and hLeb
  (normal_top_density_fibre hS phi (2 ^ k).-1)
  (normal_top_slice_represented hS).
have hk k : (2 ^ k).-1.+1 = (2 ^ k)%N by rewrite prednK // expn_gt0.
have hmon k : measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_function_total (f k)) (partial_function_total (f k.+1))).
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_and hLeb (hA k) (hA k.+1))).
  move=> y [[h1 hR] [h1' _]]; exists (f k y), (f k.+1 y).
  split=> //; split=> //; rewrite /f (h1 hR) (h1' hR) !hk.
  have [_ hle] := normal_top_height_upper_laws hR k.
  have hc : (0 <= `|coef phi y|%:E)%E by rewrite lee_fin.
  by apply: (lee_wpmul2l hc); apply: (lee_wpmul2l hc).
have hnn k : measure_almost_everywhere Leb
    (partial_extended_nonnegative_locus (partial_function_total (f k))).
  apply: (measure_almost_everywhere_mono hLeb _ (hA k)) => y [h1 hR].
  exists (f k y); split=> //; rewrite /f (h1 hR) hk.
  have [h0 _] := normal_top_height_upper_laws hR k.
  have hc : (0 <= `|coef phi y|%:E)%E by rewrite lee_fin.
  exact: (mule_ge0 hc (mule_ge0 hc h0)).
have [hinc [hgI hlim]] := measure_increasing_convergence hLeb
  (total_extended_lower_limit_specification f) (fun k => (hI k).1) hnn hmon.
have hL0 : (measure_lower_integral Leb (partial_function_total
    (total_extended_lower_limit f)) <= K0%:E)%E.
  apply: (extended_increases_to_le_bound hlim) => k.
  rewrite (measure_lower_integral_unique
    (measure_lower_integral_specification _ _) (hI k).2.2).
  exact: hK0.
have hfin : (measure_upper_integral Leb (partial_function_total
    (total_extended_lower_limit f)) < +oo)%E.
  rewrite (measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hgI.2.1).
  exact: le_lt_trans hL0 (ltry _).
have hB := (measure_finite_upper_integral_consequences hLeb hfin).2.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hinc hB)).
move=> y [[u [z [hu [hz hz']]]] [a [ha hai]]].
have hza : z = a by rewrite -hz -ha.
exists (fine z) => k; rewrite -/(f k y) (hu k).
have := extended_increases_to_upper hz' k.
move: hai; rewrite -hza; case: z {hz hza hz'} => [r _|//|_] //=.
by move/le_trans; apply; rewrite leNye.
Qed.

(** Source for [normal_top_density_height_bounded]: for L^n almost
    all y with f_phi(y) <> 0, ||<S,p,y>||(b_(2^k)(Y_{n+1}) |Y_{n+1}|)
    is bounded in k, from [normal_top_density_sup_finite] and
    [normal_top_density_fibre], in the proof of Federer 4.5.8,
    p. 482.  Supplied proof detail. *)
Lemma normal_top_density_height_bounded (phi : DTZ n) :
  measure_almost_everywhere Leb [set y | coef phi y != 0 ->
    forall hR : rep 0 (Zy y), exists M : R, forall k,
      (Uh (2 ^ k) y hR <= M%:E)%E].
Proof.
have hC := measure_almost_everywhere_countable hLeb (countableP _)
  (fun k (_ : [set: nat] k) => normal_top_density_fibre hS phi (2 ^ k).-1).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hC (normal_top_density_sup_finite phi))).
move=> y [hF [M hM]] hc hR.
have hc0 : 0 < `|coef phi y| by rewrite normr_gt0.
exists (M / `|coef phi y| ^+ 2) => k.
have := hM k; rewrite (hF k I hR) prednK ?expn_gt0 //.
have [h0 _] := normal_top_height_upper_laws hR k.
case: (Uh (2 ^ k) y hR) h0 => [u _|_|//].
  rewrite -!EFinM !lee_fin => h; rewrite ler_pdivlMr ?exprn_gt0 //.
  by rewrite expr2 mulrC -mulrA.
by rewrite (muleC _ +oo%E) gt0_mulye ?lte_fin // muleC gt0_mulye ?lte_fin.
Qed.

End NormalTopDensitySup.
