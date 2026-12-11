(** Federer (1969), 5.2.6, p. 541. The final use of
    5.2.2 receives the original weak convergence of
    the smoothed test actions from 4.1.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions RealNormUP NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground Distributions DistributionOpenRestriction
  SmoothTestSpaces SmoothTestEvaluation TestZeroExtensionSealed
  MeasureIntegralUP MeasureSubsetIntegral RealSubsetIntegralGraph SummableRealFunctionUP
  EllipticDistributionLimitUP EllipticGlobalSmoothing EllipticScalarRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticSmoothingWeakLimit.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Variable V : set X.
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.
Local Notation J := (@TestZeroExtension.operator R X R^o NX NS GX GS V setT hFull
  (fun _ _ => Logic.I) (E V hV) (E setT hFull) (ev V hV) (ev setT hFull)
  (hE V hV) (hE setT hFull)).
Local Notation restr := (@distribution_open_restriction R X R^o NX NS GX GS V setT hV hFull
  (fun _ _ => Logic.I) (E V hV) (E setT hFull) (ev V hV) (ev setT hFull)
  (hE V hV) (hE setT hFull) (D V hV) (D setT hFull) (hD V hV) (hD setT hFull)).
Variable A : DD setT hFull.
Variables (f : nat -> X -> R^o) (eps : nat -> R).

(** Source for [elliptic_scalar_smoothing_weak_limit]:
    the distributions and all their partials in Federer
    5.2.6, p. 541, converge against every original compact
    test. The integral over the whole space agrees with
    the original local integral by zero extension. *)
Theorem elliptic_scalar_smoothing_weak_limit :
  (forall n, 0 < eps n) ->
  (forall d, 0 < d -> exists N, forall n, (N <= n)%N -> eps n < d) ->
  (forall n (p : DT setT hFull), is_measure_integral mu
    (real_total_integrand (fun x => f n x*tv setT hFull p x))
    (dv setT hFull A (@elliptic_scalar_test_smoothing R m (eps n) p))%:E) ->
  @is_elliptic_scalar_distribution_limit R m V hV (restr A) f.
Proof.
move=> he hSmall hAction p.
pose a n : S := dv setT hFull A (@elliptic_scalar_test_smoothing R m (eps n) (J p)).
exists a; split.
- move=> n.
  have h := hAction n (J p).
  have hValues := @elliptic_extend_scalar_test_values R m V setT hV hFull
    (fun _ _ => Logic.I) p.
  change (tv setT hFull (J p) = tv V hV p) in hValues.
  rewrite hValues in h.
  pose g x := f n x*tv V hV p x.
  have hOff x : ~ V x -> g x = 0.
    move=> hx.
    have hZero := @smooth_test_value_outside R X R^o NX NS GX GS V (E V hV) (ev V hV)
      (hE V hV) p x hx.
    change (tv V hV p x = 0) in hZero.
    by rewrite /g hZero mulr0.
  exact: (@real_subset_integral_total R X mu V g g (a n)%:E
    (fun _ _ => erefl _) hOff).2 h.
- have hEq := @distribution_open_restriction_evaluation R X R^o NX NS GX GS
    V setT hV hFull (fun _ _ => Logic.I) (E V hV) (E setT hFull) (ev V hV) (ev setT hFull)
    (hE V hV) (hE setT hFull) (D V hV) (D setT hFull) (hD V hV) (hD setT hFull) A p.
  change (dv V hV (restr A) p = dv setT hFull A (J p)) in hEq.
  rewrite hEq=> W hW.
  have [d hd hNear] := proj1
    (metricType_numDomainType.nbhs_mdistP (dv setT hFull A (J p) : S) W) hW.
  have [r [hr hR]] := @elliptic_scalar_test_smoothing_limit R m A (J p) d hd.
  have [N hN] := hSmall r hr.
  exists N=> // n hn.
  apply: hNear.
  change (is_true (mdist (dv setT hFull A (J p) : S) (a n) < d)).
  rewrite metric_sym real_line_metric_distanceE.
  exact: hR (eps n) (he n) (hN n hn).
Qed.
End EllipticSmoothingWeakLimit.
