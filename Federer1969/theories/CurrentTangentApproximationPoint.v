(** Federer (1969), 4.3.17(1), p. 458. At a point where the
    ordinary approximation error has zero upper density, the
    exact tangent model and the local flat limit pass to T. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness ExteriorGrading CurrentSpaces
  CurrentDomain CurrentIntegrationCriterion CurrentRepresentableLinear
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentVariationSubadditive CurrentOrientationSealed
  EuclideanFullDomainMeasure
  CurrentDensityAction HausdorffMeasure
  IntegralCurrentClassesUP MeasureUP MeasureBasic MeasurePushforward
  MeasureRestriction PartialFunctionUP MeasureApproximateTangentUP
  MetricDensities MetricDensityZero MetricDensityNumericalBounds
  CurrentTangentStatement CurrentTangentResidualLimit
  CurrentTangentConePerturbation CurrentTangentOrientationPerturbation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentApproximationPoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation O T hT := (@CurrentOrientation.value
  R h2 n m Full hFull T hT).
Local Notation E T hT := [set x : XT |
  (0 < @upper_metric_density R XT m (G T hT) x)%E].
Local Notation Tangent T hT := (@current_has_original_tangent_limit
  R h2 n m T hT).

(** Source for [current_tangent_ambient_subadd]:
    The original variation's all-set triangle inequality of 4.1.5, p. 349,
    used in the comparison on p. 458. *)
Local Lemma current_tangent_ambient_subadd (T S D : C)
    (hT : Rep T) (hS : Rep S) (hD : Rep D) :
  T = S + D -> forall A, (G T hT A <= G S hS A + G D hD A)%E.
Proof.
move=> h; move: hT; rewrite h=> hT A.
rewrite !current_open_ambient_variation_actual /measure_pushforward.
exact: (@current_variation_subadditive R h2 n m Full hFull S D hS hD hT _).
Qed.

(** Source for [current_tangent_no_positive_density]:
    The zero upper-density complement in 4.3.17, p. 457, has the original
    density graph with value zero. *)
Local Lemma current_tangent_no_positive_density (T : C) (hT : Rep T) b :
  ~ E T hT b -> @upper_metric_density R XT m (G T hT) b = 0%E.
Proof.
move=> hE.
have hPos := (@metric_densities_nonnegative R XT m (G T hT) b
  (@current_open_ambient_variation_measure R h2 n m Full hFull T hT)).2.
apply/eqP; rewrite eq_le hPos andbT leNgt.
exact/negP.
Qed.

(** Source for [current_tangent_positive_density_after_approximation]:
    the positive-density points outside the error set in Federer
    4.3.17(1), p. 458, remain in the approximation's positive set. *)
Lemma current_tangent_positive_density_after_approximation (T S : C)
    (hT : Rep T) (hS : Rep S) (hD : Rep (T - S)) b :
  E T hT b -> ~ E (T - S) hD b -> E S hS b.
Proof.
move=> hE hZero.
apply: contrapT => hNo.
pose mu := G T hT.
pose nu := G S hS.
pose sigma := G (T - S) hD.
have hMu := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
have hNu := @current_open_ambient_variation_measure R h2 n m Full hFull S hS.
have hSigma := @current_open_ambient_variation_measure R h2 n m Full hFull
  (T - S) hD.
have hU : forall A, (mu A <= nu A + sigma A)%E.
  exact: (@current_tangent_ambient_subadd T S (T - S) hT hS hD
    ltac:(by rewrite addrC subrK)).
have eW (rho : set XT -> \bar R) : measure_restrict rho setT = rho.
  by apply: funext=> A; rewrite /measure_restrict setTI.
have hZ : partial_function_graph
    (@metric_density R XT m (measure_restrict sigma setT)) b 0%E.
  rewrite eW.
  apply: (@metric_density_zero_iff_upper_zero R XT m sigma b hSigma).2.
  exact: current_tangent_no_positive_density hZero.
have hN : partial_function_graph
    (@metric_density R XT m (measure_restrict nu setT)) b 0%E.
  rewrite eW; apply: (@metric_density_zero_iff_upper_zero R XT m nu b hNu).2.
  exact: current_tangent_no_positive_density hNo.
have hT0 := @current_tangent_zero_control R XT m mu nu sigma b
  hMu hNu hSigma hU hZ setT hN.
rewrite eW in hT0.
have eT := (@metric_density_zero_iff_upper_zero R XT m mu b hMu).1 hT0.
by move: hE; rewrite /mu in eT; rewrite /= eT ltxx.
Qed.

(** Source for [current_tangent_point_from_approximation]: the
    exact pointwise passage in Federer 4.3.17(1), p. 458, with
    the two ordinary triangle inequalities controlling the
    original tangent test sets. *)
Lemma current_tangent_point_from_approximation (T S : C)
    (hT : Rep T) (hS : Rep S) (hD : Rep (T - S))
    (hD' : Rep (S - T)) (b : X) (d : R) (v : V) :
  Rect (T - S) -> ~ E (T - S) hD b -> ~ E (S - T) hD' b ->
  0 < d -> partial_function_graph (@metric_density R XT m (G T hT)) b d%:E ->
  partial_function_graph (O T hT) (@euclidean_full_domain_point R n b) v ->
  Tangent S hS b -> Tangent T hT b.
Proof.
move=> hRect h0 h0' hd hTheta hV [e [w [P [he [hTheta' [hW [hP hLimit]]]]]]].
pose mu := G T hT.
pose nu := G S hS.
pose sigma := G (T - S) hD.
pose rho := G (S - T) hD'.
have hMu := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
have hNu := @current_open_ambient_variation_measure R h2 n m Full hFull S hS.
have hSigma := @current_open_ambient_variation_measure R h2 n m Full hFull
  (T - S) hD.
have hRho := @current_open_ambient_variation_measure R h2 n m Full hFull
  (S - T) hD'.
have hU : forall A, (mu A <= nu A + sigma A)%E.
  exact: (@current_tangent_ambient_subadd T S (T - S) hT hS hD
    ltac:(by rewrite addrC subrK)).
have hV' : forall A, (nu A <= mu A + rho A)%E.
  exact: (@current_tangent_ambient_subadd S T (S - T) hS hT hD'
    ltac:(by rewrite addrC subrK)).
have hS0 := @current_tangent_no_positive_density (T - S) hD b h0.
have hR0 := @current_tangent_no_positive_density (S - T) hD' b h0'.
have eW (s : set XT -> \bar R) : measure_restrict s setT = s.
  by apply: funext=> A; rewrite /measure_restrict setTI.
have hZ : partial_function_graph
    (@metric_density R XT m (measure_restrict sigma setT)) b 0%E.
  rewrite eW.
  exact: (@metric_density_zero_iff_upper_zero R XT m sigma b hSigma).2 hS0.
have hZ' : partial_function_graph
    (@metric_density R XT m (measure_restrict rho setT)) b 0%E.
  rewrite eW.
  exact: (@metric_density_zero_iff_upper_zero R XT m rho b hRho).2 hR0.
have eP : measure_approximate_tangent_cone hNX mu m b =
    measure_approximate_tangent_cone hNX nu m b.
  apply/seteqP; split=> x hx A hA.
  - apply: hx; exact: (@current_tangent_zero_control R XT m mu nu sigma b
      hMu hNu hSigma hU hZ _ hA).
  apply: hx; exact: (@current_tangent_zero_control R XT m nu mu rho b
    hNu hMu hRho hV' hZ' _ hA).
have eV : d *: v = e *: w.
  exact: (@current_tangent_weighted_orientation_perturbation R h2 n m b hFull
    T S hT hS hD d e v w hTheta hTheta' hV hW hS0).
exists d,v,P; split; first exact hd.
split; first exact hTheta.
split; first exact hV.
split.
- change (@is_current_density_action R h2 n m
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      (measure_approximate_tangent_cone hNX mu m b))
    (fun _ => d *: v) P).
  by rewrite eP eV.
exact: (@current_tangent_add_zero_density_error R h2 n m T S P b hD
  hRect h0 hLimit).
Qed.
End CurrentTangentApproximationPoint.
