(** Menne (2013), Lemma 3.6, p. 725. Use the mean Poincare
    estimate and the weak derivative tested against a cutoff
    to compare the first and second derivatives on an inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import EuclideanInnerProduct GrassmannAbbreviations EuclideanLebesgueDimensions
  EuclideanBallVolume Hom InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassHigherRestriction
  NormDifferentialLocal NormClassZeroTopology NormDifferentialDirectional
  FiniteCoordinates SphereIntegralParametric
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormRegularity NormClassOneUP
  CompactSupportFunctionUP SmoothCompactSet SmoothTestCompactRepresentation SmoothTestEvaluation
  Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  EllipticRadiusCutoff EuclideanDistributionMeasureContext ScalarNormExtendedEmbedding
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability SobolevTaylorMeasurability
  BorelFunctionBasic RealMetricBackground SummableRealFunctionUP RealTotalCharacteristicBounds.
From Federer Require Import TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ConjugateExponents RealPower RestrictedIntegralIdentity RadialHolderExtensionPolar.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevLonePassage PotentialMeanPoincareWeakInterior
  SobolevGradientLength.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import InteriorInterpolationTest GradientMeanLoneTest QuadraticFieldHigherIntegrability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalGradientInterpolation.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variables (a : T) (r : R).
Local Notation B t := [set x : T | NX (x-a) < t].
Local Notation U := (B r).
Local Notation hU := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ez := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).

Local Notation I W f t := (is_measure_integral (measure_restrict Leb W) (real_total_integrand f) t%:E).
Local Notation L W p := (total_scalar_lp (measure_restrict Leb W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (measure_restrict Leb W) p%:E).
Local Notation hR t := (@gt_ball_norm_domain_interior R m a t).
Local Notation mass t := (@euclidean_unit_ball_volume R m*t^+m).

Theorem menne_3_6_local_gradient_lone_interpolation p (u f : X -> R) (w : 'I_m -> X -> R) d a1 b1 :
  (0 < m)%N -> m%:R < p -> 0 < r ->
  L (B (2*r)) (2:R) f ->
  has_weak_derivative (hR (2*r)) (gt_one_coordinate_multiindex d) u f ->
  (forall j, L (B (2*r)) p (w j) /\
    has_weak_derivative (hR (2*r)) (gt_one_coordinate_multiindex j) f (w j)) ->
  I U (fun x => `|u x|) a1 -> I U (fun x => `|f x|) b1 ->
  b1 <= (1+(2:R)^+m)*((2:R)^+m*r*real_power (mass r) (finite_conjugate_exponent p)^-1*
      N U p (fun x => NX ([ffun j => w j x] : X))) +
    (2:R)^+m*(r/4)^-1*a1.
Proof.
move=> hm0 hmP hr hf hWeak hD huI hfI.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have hr2 : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
have hrr : 0 < r < 2*r by apply/andP; split=> //; lra.
have hfP := @menne_3_6_quadratic_coordinate_higher_integrability R m a p (2*r) f w hm0 hmP hr2 hf hD.
have hSub : U `<=` B (2*r) by move=> x hx; exact: lt_trans hx (andP hrr).2.
have hl j := (@gt_ball_lp_restriction R m a p r (2*r) _ (ltW hp)
  (ltW (andP hrr).2) (hD j).1).1.
pose ell x := NX ([ffun j => w j x] : X).
have hell : L U p ell.
  apply: (@gt_sobolev_gradient_length_lp R T m mu hm p (ltW hp)).
  move=> j.
  have e : (fun x : T => [ffun l => w l x] j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: hl.
have [avg [hMean [hC hCentre]]] := @gt_7_45_weak_interior_ball_mean_poincare R m a p r (2*r)
  f w hm0 hp hrr hfP hD hell.
pose c := avg/mass r.
have hMass : mu setT=(mass r)%:E.
  rewrite /measure_restrict setIT.
  have e : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hMass0 : 0 <= mass r := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have [e [he hEq]] := @gt_7_5_finite_mass_lone_bound R T mu hm p hp (mass r)
  (fun x => f x-c) hMass0 hMass hC.
have hVol := real_power_nonnegative (mass r) ((finite_conjugate_exponent p)^-1).
have hE : e <= (2:R)^+m*r*real_power (mass r) ((finite_conjugate_exponent p)^-1)*N U p ell.
  apply: le_trans (ler_norm e) (le_trans hEq _).
  have h := ler_wpM2l hVol hCentre.
  by move: h; rewrite [real_power _ _ * ((2:R)^+m * r * _)]mulrCA mulrA.
have [theta [z [hTheta [hBound [hz hzL]]]]] := @menne_3_6_interior_interpolation_test R m a r hr.
have hl0 : 0 < mass (r/2).
  by rewrite mulr_gt0 ?exprn_gt0 ?divr_gt0 ?ltr0n //; exact: (euclidean_unit_ball_volumeE R m).2.
have hz0 := lt_le_trans hl0 hzL.
have hWM := @gt_ball_lebesgue_measurable R m a r.
have hW := @giusti_10_3_weak_derivative_restrict R m U (B (2*r)) (hR r) (hR (2*r)) hSub 1%N
  (gt_one_coordinate_multiindex d) u f hWeak.
have [_ _ hTest] := hW.
have [s [hsu hsf]] := hTest theta.
rewrite expr1 mulN1r in hsf.
have hfu := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hWM).2 hsf.
have huu := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hWM).2 hsu.
have hInv : 0 <= (r/4)^-1 by rewrite invr_ge0 divr_ge0 ?ltW ?ler0n.
have hPsi : forall x, `|diff d theta x| <= (r/4)^-1.
  move=> x; case: (pselect (U x))=> hx; first exact: hBound d x hx.
  have h0 := smooth_test_value_outside hS (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex d)) theta) hx.
  change (diff d theta x=0) in h0.
  by rewrite h0 normr0.
have hRaw := @menne_3_6_gradient_lone_from_test R T mu hm u f (sv theta) (diff d theta) c a1 e b1 (-s)
  (mass r) z (r/4)^-1 hMass0 hz0 hInv hMass hTheta hPsi huI he hfI hz hfu ltac:(by rewrite opprK).
have eM : mass r=(2:R)^+m * mass (r/2).
  have eScale : (2:R)*(r/2)=r by rewrite mulrC divfK ?pnatr_eq0.
  by rewrite -{1}eScale exprMn mulrCA.
have hMZ : mass r/z <= (2:R)^+m.
  rewrite (ler_pdivrMr _ _ hz0) eM.
  exact (ler_wpM2l (exprn_ge0 _ (ler0n R 2)) hzL).
have ha0 : 0 <= a1.
  have hh := @total_integral_nonnegative R T mu _ _ hm (fun x => normr_ge0 (u x)) huI.
  by move: hh; rewrite lee_fin.
have he0 : 0 <= e.
  have hh := @total_integral_nonnegative R T mu _ _ hm (fun x => normr_ge0 (f x-c)) he.
  by move: hh; rewrite lee_fin.
have hB : 0 <= e+(r/4)^-1*a1 := addr_ge0 he0 (mulr_ge0 hInv ha0).
have h' := lerD (lexx e) (ler_wpM2r hB hMZ).
apply: le_trans hRaw (le_trans h' _).
have eSum : e+(2:R)^+m*(e+(r/4)^-1*a1) =
    (1+(2:R)^+m)*e+(2:R)^+m*(r/4)^-1*a1 by ring.
rewrite eSum.
apply: lerD; last exact: lexx.
exact (ler_wpM2l (addr_ge0 ler01 (exprn_ge0 _ (ler0n R 2))) hE).
Qed.
End LocalGradientInterpolation.
