(** OpenAI (2026), Lemma 7.2. Change of centre in the height integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric InnerNormInequalities MetricSubsetBackground
  InnerNormedTopology RealMetricBackground MeasureUP MeasureBasic MeasureSupport
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  SummableRealArithmetic MeasurePushforward HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardFiniteSecondFundamentalForm
  AllardFiniteTangentProjector AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube NearestDifferential
  ShapeTrace TiltBlock RadialWeights TubeTilt RadialField RadialProjection ShapeBound
  ProjectedRadius HeightVectorBounds.
From Federer Require Import MetricClosedBalls MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction PartialZeroExtension RestrictedIntegralIdentity.
From OpenAI2026aer Require Import ProjectionMass IntegralCauchy
  HeightLower MassLinear FailureRadialGradient FailureRadialHeightCost.
From OpenAI2026aer Require Import FailureRadialDisk.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialAdjacent.
Variable R : realType.
Variables n m : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hB hB basis).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (S K : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation disp := (fun x : X => x-P x).
Local Notation dz := (fun z : L => disp (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).
Local Notation tilt := (aer_tube_tilt tube).
Variables (c : X) (F : E -> Hom E E).
Local Notation chord := (fun x : X => P x-c).
Local Notation rho := (fun x : X => N (chord x)).
Local Notation t := (fun x : X => (rho x)^+2).
Local Notation u := (fun y : X => (N (y-c))^-1 *: tau y (y-c)).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation Z := (fun x : X => rho x *: v x).
Local Notation W := (fun x : X => tau (P x) (chord x)).
Hypothesis dp : is_norm_class_one_field N N U P F.

Hypothesis var : allard_local_varifold V.
Local Notation base := (fun z : L => P (pos z)).
Local Notation disk s := (base @^-1` @metric_closed_ball R X c s).
Local Notation raw s f b :=
  (is_measure_integral (measure_restrict V (disk s)) (real_total_integrand f) b%:E).
Variable r : R.
Hypothesis rp : 0 < r.
Local Notation a := (1:R).
Local Notation g z := (a*aer_psi 4 r (t (pos z))).
Local Notation w := (fun z => (N (dz z))^+2).
Local Notation H z := (g z*w z).

Variable w0 : X.
Local Notation other s := (base @^-1` @metric_closed_ball R X w0 s).

(** Source for [aer_failure_radial_shift]: blueprint eq:ce:limitfrequency.
    The smaller disc is allowed to have a different centre. *)
Lemma aer_failure_radial_shift (s I H0 : R) :
  mdist c w0+s <= 3*r/4 -> measure_measurable V (other s) ->
  is_measure_integral (measure_restrict V (other s)) (real_total_integrand w) I%:E ->
  int (fun z => H z) H0 -> (1/2)*I <= H0.
Proof.
move=> wide meas plain weighted.
have part := real_total_integral_scale (measure_restrict_is_measure var.1 (other s))
  (1/2) plain.
apply: (aer_restricted_minorant var.1 meas part weighted).
- move=> z near0; apply: (ler_wpM2r (sqr_ge0 _)).
  have sm : rho (pos z) <= 3*r/4.
    rewrite -inner_metric_distanceE metric_sym.
    exact (le_trans (metric_triangle c w0 (base z))
      (le_trans (lerD (lexx _) near0) wide)).
  have lo := inner_norm_nonnegative hB (chord (pos z)).
  have bound := aer_phi_inner 3 rp (lerXn2r 2 lo (le_trans lo sm) sm).
  have k0 : (1/2:R) <= 2*4*(7/16)^+3.
    by rewrite !exprS expr0; lra.
  rewrite [in leRHS]mul1r /aer_psi.
  exact (le_trans k0 (ler_wpM2l (mulr_ge0 (ler0n R 2) (ler0n R 4)) bound)).
move=> z _; rewrite mul1r.
exact (mulr_ge0 (andP (aer_psi_bounds 4 r (sqr_ge0 _))).1 (sqr_ge0 _)).
Qed.

(** Source for [aer_failure_radial_enlarge]: blueprint eq:ce:limitfrequency.
    The height is bounded by the plain moment on any larger disc. *)
Lemma aer_failure_radial_enlarge (s I H0 : R) :
  r <= s -> measure_measurable V (disk s) ->
  raw s w I -> int (fun z => H z) H0 -> H0 <= 8*I.
Proof.
move=> wide meas plain hi.
have part := real_total_integral_scale (measure_restrict_is_measure var.1 (disk s))
  8 plain.
apply: (aer_restricted_majorant var.1 meas hi part).
- move=> z _; apply: (ler_wpM2r (sqr_ge0 _)).
  rewrite mul1r.
  have bd := (andP (aer_psi_bounds 4 r (sqr_ge0 (rho (pos z))))).2.
  by apply: le_trans bd _; lra.
move=> z nz.
have out : ~ disk r z := fun small => nz (le_trans small wide).
have large := @aer_failure_radial_off R n m U S c r rp z out.
by rewrite (@aer_psi_outside R 4 _ _ isT rp large) mulr0 mul0r.
Qed.
End FailureRadialAdjacent.
