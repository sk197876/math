(** Federer (1969), 5.2.8(1), (3), (5), p. 544, with 3.2.13, p. 250.
    For a kernel K continuous off the origin and positively homogeneous
    of degree lambda, and for s = m+lambda+delta, the integral of
    |w|^delta ||K(w)|| over B(0,rho)-B(0,eps) is kappa (rho^s-eps^s)/s
    when s is not zero and kappa (log rho - log eps) when s is zero;
    over B(0,rho) it is kappa rho^s/s when s>0. Here kappa is the
    integral of ||K|| over the unit sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity RealMetricBackground
  NormClassOneUP NormClassOneLaws NormClassZeroWhole NormDifferentialLocal NormRegularity
  NormRegularityOperations NormRegularityBilinear NormClassHigherRestriction
  ScalarApproximateTargetTopology FlatExponentialAnalytic RealPowerDifferential
  EuclideanLebesgueDimensions EuclideanNormClosedBalls MetricClosedBalls TopologicalBorel
  EuclideanDistributionMeasureContext MeasureFiniteClosure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  LebesgueScalarMeasure HausdorffMeasure SphereConstantIntegral
  RealPower RealPowerSuccessor RealPowerRadialIntegral RealExponentialSealed
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness MeasureIntegralComparison
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  TotalScalarCutoff LebesgueRightClosedIntegral ExtendedRealOrderTopology
  EssentialHomogeneityUP EssentialKernelMeasurability EssentialKernelUnitBounds
  EssentialKernelPolarEstimate TotalVectorNormIntegrability
  HomogeneousAnnulusPolarSegment HomogeneousAnnulusPolarCore HomogeneousAnnulusPolarIntegrable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [pselect_cutoff_subset_integral]: Federer 2.4.10,
    p. 85, the subset convention, supporting 5.2.8, p. 544: the integral
    of the function cut off to A is the integral over A. *)
Lemma pselect_cutoff_subset_integral (R : realType) (X : choiceType)
    (nu : set X -> \bar R) (A : set X) (F : X -> R) a :
  is_measure_integral nu (real_total_integrand (fun x => if pselect (A x) then F x else 0)) a <->
  is_measure_subset_integral nu A (real_total_integrand F) a.
Proof.
have hG x y : partial_function_graph
    (real_total_integrand (fun x => if pselect (A x) then F x else 0)) x y <->
  partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) A
    (real_total_integrand F)) x y.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
  case: (pselect (A x))=> hA; split.
  - by move=> hy; left.
  - by move=> [[_ hy]|[hn _]].
  - by move=> <-; right.
  - by move=> [[h _]|[_ ->]].
split=> h.
- exact: (measure_integral_graph_equivalent hG h).
- exact: (measure_integral_graph_equivalent (fun x y => iff_sym (hG x y)) h).
Qed.

Section AnnulusPolar.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (lebesgue_scalar_is_measure R).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation absN := (fun t : R^o => `|t|).
Local Notation habs := (@scalar_absolute_value_norm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable K : X -> V.

(** Source for [closed_ball_norm]: Federer 5.2.8, p. 542, the balls
    B(0,r) of the statement, described through the Euclidean norm. *)
Local Lemma closed_ball_norm r x : ball r x <-> N x <= r.
Proof.
change (@metric_closed_ball R T 0 r x <-> N x <= r).
rewrite (@euclidean_norm_closed_ballE R m 0 r).
change (N (x-0) <= r <-> N x <= r).
by rewrite subr0.
Qed.

(** Source for [closed_ball_measurable]: Federer 5.2.8, p. 542; the
    closed balls are Borel sets, hence Lebesgue measurable. *)
Local Lemma closed_ball_measurable r : measure_measurable mu (ball r).
Proof.
exact: (@euclidean_distribution_measure_borel R m (ball r)
  (closed_borel_set (@metric_closed_ball_closed R T 0 r))).
Qed.

(** Source for [weighted_kernel_properties]: Federer 5.2.8, p. 544.
    The function |w|^delta ||K(w)|| is the norm of the kernel
    |w|^delta K(w), which is continuous off the origin and positively
    homogeneous of degree lambda+delta. Hence it is measurable,
    positively homogeneous, bounded on the unit sphere, and its integral
    over the unit sphere is that of ||K||. *)
Local Lemma weighted_kernel_properties degree delta kappa :
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa%:E ->
  let f := fun w : X => (real_power (N w) delta * NV (K w) : R^o) in
  let K2 := fun w : X => real_power (N w) delta *: K w in
  norm_class_zero N NV punctured K2 /\
  kernel_positively_homogeneous (degree+delta) K2 /\
  (forall w, NV (K2 w) = f w) /\
  is_measure_measurable_function mu (real_total_integrand f) /\
  kernel_positively_homogeneous (degree+delta) f /\
  is_measure_subset_integral H S (real_total_integrand f) kappa%:E /\
  exists B : R, forall u, N u = 1 -> `|f u| <= B.
Proof.
move=> hK hHom hKappa f K2.
have hNwhole : norm_class_zero N absN setT (fun x : X => (N x : R^o)).
  apply: (@norm_continuous_whole_class_zero R X R^o N absN hN habs (fun x => N x))=> x.
  exact: continuous_comp (@real_norm_metric_norm_continuous R X N hN x)
    (@real_scalar_norm_identity_continuous R (N x : real_line_metric R)).
have hNpunct : norm_class_zero N absN punctured (fun x : X => (N x : R^o)).
  exact: (norm_class_zero_open_restriction (fun _ _ => Logic.I) (fun x hx => (hK x hx).1) hNwhole).
have hPowD x (hx : 0 < x) := @norm_differential_restrict R R^o R^o absN absN setT
  (fun y : R^o => is_true (0 < y)) (fun y => real_power y delta) x (real_power_linear_term delta x)
  (fun _ _ => Logic.I) (@scalar_positive_domain_interior R x hx) (@real_power_differential R delta x hx).
have hPow := @norm_everywhere_differentiable_class_zero R R^o R^o absN absN habs
  (fun y : R^o => is_true (0 < y)) _ _ hPowD.
have hMap x : punctured x -> is_true (0 < (N x : R^o)).
  by move=> hx; rewrite (@real_norm_positive R X N hN.1 hN.2).
have hComp := norm_class_compose_on hMap ((norm_class_zeroP hN habs punctured _).2 hNpunct)
  ((norm_class_zeroP habs habs (fun y : R^o => is_true (0 < y)) _).2 hPow).
have hProd := norm_class_scalar_product hComp ((norm_class_zeroP hN hNV punctured K).2 hK).
have hK2 : norm_class_zero N NV punctured K2 := norm_class_continuous hProd.
have hHom2 : kernel_positively_homogeneous (degree+delta) K2.
  move=> x t hx ht; rewrite /K2 (hHom x t hx ht) (real_seminorm_scale hN.1) (gtr0_norm ht).
  rewrite real_power_product ?(ltW ht) ?(real_seminorm_nonnegative hN.1) //.
  rewrite (real_power_add_exponents_positive _ _ ht) !scalerA; congr (_ *: _); ring.
have hK2f w : NV (K2 w) = f w.
  by rewrite /K2 /f (real_seminorm_scale hNV.1) (ger0_norm (real_power_nonnegative _ _)).
have hfEq : (fun w => NV (K2 w)) = f by apply: funext=> w; exact: hK2f.
have hMeas : is_measure_measurable_function mu (real_total_integrand f).
  rewrite -hfEq.
  exact: (@total_vector_norm_integrand_measurable R X V NV hNV mu hm K2
    (@essential_kernel_measurable R m V NV hNV K2 hK2)).
have hHomf : kernel_positively_homogeneous (degree+delta) f.
  move=> x t hx ht; rewrite -!hK2f (hHom2 x t hx ht) (real_seminorm_scale hNV.1).
  by rewrite (ger0_norm (real_power_nonnegative _ _)).
have hUnit u : N u = 1 -> f u = NV (K u).
  by move=> hu; rewrite /f hu real_power_one_base mul1r.
have hKappaf : is_measure_subset_integral H S (real_total_integrand f) kappa%:E.
  apply: (measure_integral_graph_equivalent _ hKappa)=> u y.
  rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
  split=> [[[hu hy]|hn]|[[hu hy]|hn]]; try by right.
  - by left; split=> //; rewrite (hUnit u hu).
  - by left; split=> //; rewrite -(hUnit u hu).
have hP : kernel_logarithmic_polynomial degree (fun _ : X => (0 : V)) by left.
have hLog x : punctured x -> K x = RealExponential.logarithm (N x) *: (0 : V) + K x.
  by move=> _; rewrite scaler0 add0r.
have [A0 [B [_ [hB0 [_ hBound]]]]] :=
  @essentially_homogeneous_kernel_bounded_unit_profiles R m V NV hNV degree K
    (fun _ => 0) K hK hP hLog.
split; first exact hK2.
split; first exact hHom2.
split; first exact hK2f.
split; first exact hMeas.
split; first exact hHomf.
split; first exact hKappaf.
exists B=> u hu.
by rewrite (hUnit u hu) ger0_norm ?(real_seminorm_nonnegative hNV.1) // hBound.
Qed.

(** Source for [scalar_homogeneous_annulus_integral]: Federer
    5.2.8, p. 544, the polar computation on the annulus for a scalar
    kernel f, measurable, positively homogeneous of degree d and
    bounded on the unit sphere:
    int_{B(0,rho)-B(0,eps)} f dL^m = kappa int_eps^rho r^(m+d-1) dr,
    where kappa is the integral of f over the unit sphere. *)
Theorem scalar_homogeneous_annulus_integral (f : X -> R^o) d B kappa e rho c :
  (0 < m)%N -> 0 < e -> e <= rho ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  kernel_positively_homogeneous d f ->
  (forall u, N u = 1 -> `|f u| <= B) ->
  is_measure_subset_integral H S (real_total_integrand f) kappa%:E ->
  is_measure_subset_integral L `[e,rho]
    (real_total_integrand (fun r : R => real_power r (m%:R+d-1))) c%:E ->
  is_measure_subset_integral mu (ball rho `\` ball e) (real_total_integrand f) (kappa * c)%:E.
Proof.
move=> hDim he her hMeas hHomf hB hKappaf hc.
pose A := ball rho `\` ball e.
pose P := [set r : R | r <= rho /\ ~ (r <= e)].
have hAP x : A x <-> P (N x).
  split.
  - move=> [h1 h2]; split; first exact: (closed_ball_norm rho x).1 h1.
    by move=> h; apply: h2; exact: (closed_ball_norm e x).2 h.
  - move=> [h1 h2]; split; first exact: (closed_ball_norm rho x).2 h1.
    by move=> h; apply: h2; exact: (closed_ball_norm e x).1 h.
have hAmeas : measure_measurable mu A :=
  @measure_measurable_difference R X mu hm _ _ (closed_ball_measurable rho) (closed_ball_measurable e).
have hAnn x : A x -> e < N x /\ N x <= rho.
  move=> /hAP [h1 h2]; split=> //; by rewrite ltNge; apply/negP.
have [c0 hc0] := @homogeneous_annulus_integrable R m f A d B e rho
  hDim he her hAmeas hAnn hMeas hHomf hB.
pose J := total_scalar_cutoff (`]e,rho] : set R) (fun r : R => real_power r (m%:R+d-1)).
have hJ : is_measure_integral L (real_total_integrand J) c%:E :=
  lebesgue_right_closed_cutoff_integral hc.
have hJpos r : 0 < r -> J r = if pselect (P r) then real_power r (m%:R+d-1) else 0.
  move=> hr.
  case: (pselect (`]e,rho] r))=> hI.
  - rewrite /J total_scalar_cutoff_on //.
    move: hI; rewrite /= in_itv /= => /andP [h1 h2].
    case: (pselect (P r))=> // hn; exfalso; apply: hn; split=> //.
    by apply/negP; rewrite -ltNge.
  - rewrite /J total_scalar_cutoff_off //.
    case: (pselect (P r))=> // [[h1 h2]]; exfalso; apply: hI.
    rewrite /= in_itv /= h1 andbT ltNge; exact/negP.
have hJneg r : r <= 0 -> J r = 0.
  move=> hr; rewrite /J total_scalar_cutoff_off //.
  rewrite /= in_itv /= => /andP [h1 _].
  by move: (lt_le_trans (lt_trans he h1) hr); rewrite ltxx.
have hInt := @homogeneous_radial_polar_integral R m f A P J d kappa c
  hDim hHomf hKappaf hAP (ex_intro _ c0%:E hc0) hJpos hJneg hJ.
exact: (pselect_cutoff_subset_integral _ _ _ _).1 hInt.
Qed.

(** Source for [annulus_polar_integral_general]: Federer 5.2.8,
    p. 544. The annular integral equals kappa times the radial integral
    of r^(s-1) over eps<r<=rho, where s = m+lambda+delta. *)
Local Lemma annulus_polar_integral_general degree delta kappa e rho c :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa%:E ->
  is_measure_subset_integral L `[e,rho]
    (real_total_integrand (fun r : R => real_power r (m%:R+degree+delta-1))) c%:E ->
  is_measure_subset_integral mu (ball rho `\` ball e)
    (real_total_integrand (fun w => real_power (N w) delta * NV (K w))) (kappa * c)%:E.
Proof.
move=> hDim he her hK hHom hKappa hc.
have [_ [_ [_ [hMeas [hHomf [hKappaf [B hB]]]]]]] :=
  @weighted_kernel_properties degree delta kappa hK hHom hKappa.
have hExp : m%:R+degree+delta-1 = m%:R+(degree+delta)-1 by rewrite addrA.
rewrite hExp in hc.
exact: (scalar_homogeneous_annulus_integral hDim he her hMeas hHomf hB hKappaf hc).
Qed.

(** Source for [homogeneous_annulus_polar_integral]: Federer 5.2.8(1),
    (3), (5), p. 544, the annular polar identity for s =
    m+lambda+delta different from zero:
    int_{B(0,rho)-B(0,eps)} |w|^delta ||K(w)|| dL^m w
      = kappa (rho^s - eps^s)/s,
    where kappa is the integral of ||K|| over the unit sphere. *)
Theorem homogeneous_annulus_polar_integral degree delta kappa e rho :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa%:E ->
  m%:R + degree + delta != 0 ->
  is_measure_subset_integral mu (ball rho `\` ball e)
    (real_total_integrand (fun w => real_power (N w) delta * NV (K w)))
    (kappa * ((real_power rho (m%:R+degree+delta) - real_power e (m%:R+degree+delta))
      / (m%:R+degree+delta)))%:E.
Proof.
move=> hDim he her hK hHom hKappa hs.
have hc := @real_power_segment_integral R (m%:R+degree+delta) e rho hs he her.
rewrite [(_ - _) / _]mulrC.
exact: (annulus_polar_integral_general hDim he her hK hHom hKappa hc).
Qed.

(** Source for [homogeneous_annulus_polar_logarithm]: Federer 5.2.8,
    p. 544, the annular polar identity in the exceptional case
    m+lambda+delta = 0, where the radial integral is
    int_eps^rho r^(-1) dr = log rho - log eps. *)
Theorem homogeneous_annulus_polar_logarithm degree delta kappa e rho :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa%:E ->
  m%:R + degree + delta = 0 ->
  is_measure_subset_integral mu (ball rho `\` ball e)
    (real_total_integrand (fun w => real_power (N w) delta * NV (K w)))
    (kappa * (RealExponential.logarithm rho - RealExponential.logarithm e))%:E.
Proof.
move=> hDim he her hK hHom hKappa hs.
have hc := @logarithm_segment_integral R e rho he her.
rewrite -sub0r -hs in hc.
exact: (annulus_polar_integral_general hDim he her hK hHom hKappa hc).
Qed.

(** Source for [homogeneous_ball_polar_integral]: Federer 5.2.8,
    p. 544, the case eps = 0 of the annular identity, valid for
    s = m+lambda+delta > 0:
    int_{B(0,rho)} |w|^delta ||K(w)|| dL^m w = kappa rho^s / s. *)
Theorem homogeneous_ball_polar_integral degree delta kappa rho :
  (0 < m)%N -> 0 < rho -> 0 < m%:R + degree + delta ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa%:E ->
  is_measure_subset_integral mu (ball rho)
    (real_total_integrand (fun w => real_power (N w) delta * NV (K w)))
    (kappa * (real_power rho (m%:R+degree+delta) / (m%:R+degree+delta)))%:E.
Proof.
move=> hDim hrho hs hK hHom hKappa.
have [hK2 [hHom2 [hK2f [hMeas [hHomf [hKappaf _]]]]]] :=
  @weighted_kernel_properties degree delta kappa hK hHom hKappa.
pose f := fun w : X => (real_power (N w) delta * NV (K w) : R^o).
pose K2 := fun w : X => real_power (N w) delta *: K w.
have hs' : 0 < m%:R + (degree+delta) by rewrite addrA.
have hP : kernel_logarithmic_polynomial (degree+delta) (fun _ : X => (0 : V)) by left.
have hLog x : x != 0 -> K2 x = RealExponential.logarithm (N x) *: (0 : V) + K2 x.
  by move=> _; rewrite scaler0 add0r.
have [beta [gamma [a [b [_ [_ [ha _]]]]]]] := @essential_kernel_polar_estimate R m V NV hNV (degree+delta)
  K2 (fun _ => 0) K2 rho hDim hs' hrho hK2 hP hHom2 hLog.
have hInt : is_measure_integrable mu
    (real_total_integrand (fun x => if pselect (ball rho x) then f x else 0)).
  exists a%:E; apply: (measure_integral_graph_equivalent _ ha)=> x y.
  rewrite !real_total_integrand_graph.
  case: (pselect (ball rho x))=> hx //.
  by split=> <-; congr (_%:E); [symmetry|]; exact: (hK2f x).
pose P := [set r : R | r <= rho].
have hAP x : ball rho x <-> P (N x) := closed_ball_norm rho x.
pose J := positive_radius_power (m%:R+degree+delta) rho.
have hJpos r : 0 < r -> J r = if pselect (P r) then real_power r (m%:R+(degree+delta)-1) else 0.
  move=> hr; rewrite /J /positive_radius_power hr /= addrA.
  case: (pselect (P r))=> hP'; first by rewrite hP'.
  by case: ifP=> // h; exfalso; apply: hP'.
have hJneg r : r <= 0 -> J r = 0.
  by move=> hr; rewrite /J /positive_radius_power ltNge hr.
have hJ := @positive_radius_power_integral R (m%:R+degree+delta) rho hs hrho.
have hRes := @homogeneous_radial_polar_integral R m f (ball rho) P J (degree+delta) kappa _
  hDim hHomf hKappaf hAP hInt hJpos hJneg hJ.
rewrite [real_power _ _ / _]mulrC.
exact: (pselect_cutoff_subset_integral _ _ _ _).1 hRes.
Qed.

(** Source for [sphere_norm_integral_nonnegative]: Federer 5.2.8,
    p. 543, the coefficient kappa_0 = int_S ||K|| dH^(m-1) is
    nonnegative. *)
Lemma sphere_norm_integral_nonnegative kappa :
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa%:E ->
  0 <= kappa.
Proof.
move=> hKappa.
have hZero := @sphere_constant_subset_integral R m (m-1) 1 0 (fun _ => 0) (lexx 0) (fun _ _ => erefl).
rewrite mul0e in hZero.
have hDom : measure_almost_everywhere H (partial_extended_le_locus
    (partial_function_zero_extension (0 : extended_real_line R) S (real_total_integrand (fun _ : X => 0)))
    (partial_function_zero_extension (0 : extended_real_line R) S (real_total_integrand (fun x => NV (K x))))).
  apply: (@measure_almost_everywhere_mono R X H hH setT _ _ (measure_almost_everywhere_true hH))=> u _.
  case: (pselect (S u))=> hu.
  - exists 0%E, (NV (K u))%:E; split.
      rewrite partial_function_zero_extension_graph; left; split=> //.
      by apply/real_total_integrand_graph.
    split.
      rewrite partial_function_zero_extension_graph; left; split=> //.
      by apply/real_total_integrand_graph.
    by rewrite lee_fin (real_seminorm_nonnegative hNV.1).
  - exists 0%E, 0%E; split.
      by rewrite partial_function_zero_extension_graph; right.
    split; last exact: lexx.
    by rewrite partial_function_zero_extension_graph; right.
have h := @measure_integral_monotone R X H hH _ _ 0%E kappa%:E hZero hKappa hDom.
by rewrite lee_fin in h.
Qed.

(** Source for [homogeneous_annulus_polar_bound]: Federer 5.2.8(1),
    (3), (5), p. 544, the estimate in the printed form: for s =
    m+lambda+delta different from zero,
    int_{B(0,rho)-B(0,eps)} |w|^delta ||K(w)|| dL^m w
      <= kappa |s|^(-1) (rho^s + eps^s). *)
Theorem homogeneous_annulus_polar_bound degree delta kappa e rho a :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa%:E ->
  m%:R + degree + delta != 0 ->
  is_measure_subset_integral mu (ball rho `\` ball e)
    (real_total_integrand (fun w => real_power (N w) delta * NV (K w))) a%:E ->
  a <= kappa * `|m%:R + degree + delta|^-1 *
    (real_power rho (m%:R+degree+delta) + real_power e (m%:R+degree+delta)).
Proof.
move=> hDim he her hK hHom hKappa hs ha.
have hValue := homogeneous_annulus_polar_integral hDim he her hK hHom hKappa hs.
have [->] := measure_integral_unique ha hValue.
have hk := sphere_norm_integral_nonnegative hKappa.
rewrite -mulrA.
set s := m%:R + degree + delta.
set x := real_power rho s; set y := real_power e s.
have hx : 0 <= x := real_power_nonnegative _ _.
have hy : 0 <= y := real_power_nonnegative _ _.
have hnB : `|x - y| <= x + y.
  by apply: le_trans (ler_normB x y) _; rewrite (ger0_norm hx) (ger0_norm hy).
have hi : 0 <= `|s|^-1 by rewrite invr_ge0.
have hq : (x - y) / s <= `|s|^-1 * (x + y).
  apply: le_trans (ler_norm _) _.
  rewrite normrM normfV mulrC.
  exact: (ler_wpM2l hi hnB).
exact: (ler_wpM2l hk hq).
Qed.
End AnnulusPolar.
