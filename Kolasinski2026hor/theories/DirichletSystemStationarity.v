(** MK2, Lemma 7.6. Read the stationary distribution on
    Menne's system tests, with the same actual differential. *)
From Federer Require Import EuclideanDistributionMeasureContext SmoothCompactSet
  SmoothTestRepresentation SmoothTestEvaluation EllipticSystemForms CurrentClassOneMapDifferential
  NormRegularity NormMetric.
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates EllipticCoordinateEnergy
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  Distributions CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  RestrictedIntegralIdentity MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP SymmetricMonomialTuples SubspaceCarrier.
From GT2001 Require Import SobolevTraceGradientApproximation.
From Giusti2003 Require Import SquareIntegrablePairing DirichletTestGradientEmbedding.
From MK2 Require Import EllipticOperators WeakVectorTestCoordinates DirichletGradientFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletSystemStationarity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation V := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation S := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation XT := (real_norm_metric_space GX).
Local Notation DS := (@distribution_smooth_space R X Y NX NY GX GY U hU).
Local Notation ev := (@distribution_smooth_value R X Y NX NY GX GY U hU).
Local Notation hS := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation d phi := (@current_map_differential R m k U phi).

Theorem mk2_7_6_distribution_stationarity_system_test (DG : H -> Hom H R^o) (F : X -> H) :
  @mk2_6_2_L_action R m k U hU U DG F 0 ->
  forall phi, is_elliptic_system_test U phi ->
  is_measure_integral mu (real_total_integrand (fun x => DG (F x) (d phi x))) 0%E.
Proof.
move=> hSta phi [hClass [K [hK [hKU hOff]]]].
have hKT : @compact XT K.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
  change (@compact XT ((fun x : T => x) @` K)) in h.
  by rewrite image_id in h.
pose carrier := @Build_smooth_compact_set R X NX GX U K hKU hKT.
have [theta hTheta] := @smooth_test_represents_compact_function
  R X Y NX NY GX GY U DS ev hS carrier phi hClass hOff.
have hDiff x : U x -> d (tv theta) x=d phi x.
  move=> hx; symmetry.
  exact: (@current_map_differential_domain_agreement R m k U phi (tv theta)
    (fun x hx => esym (hTheta x hx)) (hClass 1%N) x hx).
have hZero : value (0 : DD) theta = 0.
  change (hom_as_linear (hom_as_linear value 0) theta = 0).
  by rewrite linear0 hom_as_linearE hom_zeroE.
have hI := hSta theta.
rewrite setIid hZero oppr0 in hI.
have hQ := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).2 hI.
apply: (@measure_integral_almost_equal R T mu hm _ _ _ hQ).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
exists (DG (F x) (d phi x))%:E.
by rewrite !real_total_integrand_graph hDiff.
Qed.
End DirichletSystemStationarity.
