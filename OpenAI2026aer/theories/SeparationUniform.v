(** OpenAI (2026), Proposition 4.3. Choice of the constants
    for separated configurations on an interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Federer Require Import EuclideanBallVolume RealExponentialLaws
  NormOperatorNormUP ContinuousOperatorUP InnerNormInequalities MeasureRestriction
  EuclideanRectangularAdjoint NormDifferentialLocal.
From OpenAI2026aer Require Import
  ChartCoordinates SelectionLaws FixedChartConfiguration DilationRoom
  BaseDilation DilationMetric GaussianCoordinates GaussianBalance HorizontalScaling
  ContactBad ContactMassOrder ContactCellLaw ContactCellInterior ContactSmallTest
  ContactSmallThreshold ContactSmallScaled ContactInteriorUniform ContactMetric
  TotalVariation MassVariation InwardSelection
  SeparationPhysical SeparationPlan SeparationPlanApplication SeparationGeometry
  SeparationRooms SeparationChartLists SeparationBottomRule SeparationPatchScale
  SeparationScalarSupply SeparationAllowance SeparationDepth SeparationEnvelope
  SeparationTransportRule SeparationChartScales SeparationSchedule
  SeparationCoordinateTransport SeparationIsomorphism SeparationDilation.

From OpenAI2026aer Require Import SeparationAtChart SeparationNumerical
  SeparationInduction SeparationAccuracy ScaledVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationUniform.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).



Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).



Local Notation vol := (@euclidean_unit_ball_volume R m).
Local Notation h0 := ((1:R)/128).
Local Notation log := (@RealExponential.logarithm R).
Local Notation d0 := (n-m)%N.
Variables (curved : bool) (j q : nat) (qp : (0 < q)%N) (k kappa : R).
Local Notation interior d := (@aer_contact_signed_interior R n m curved j d k kappa).
Local Notation goal := (@aer_separation_physical R n m curved j q qp k kappa).
Local Notation J0 := (@aer_gaussian_transition_constant R n).
Local Notation curv := ((2:R)^+m*(1+2^+m*k^+2)).

(** Source for [aer_separation_uniform]: blueprint
    ct:separated and eq:ct:b-choice. First choose the
    admissible exceptional fraction. The constants
    for the smaller multiplicities are made uniform
    before choosing the lower bound on t. *)
Theorem aer_separation_uniform :
  (0 < m <= n)%N -> (2 <= j)%N -> (1 < q)%N ->
  0 <= k -> 0 < kappa -> (curved = false -> k = 0) ->
  (forall d, (0 < d < q)%N -> exists c t, interior d c t) ->
  exists delta0 : R, 0 < delta0 /\
  forall delta P0 Cmaj, 0 < delta <= delta0 -> 0 < P0 ->
    exists C t0, [ /\ 1 <= C, 1 < t0 & goal P0 Cmaj delta C t0 ].
Proof.
move=> md jp large kn kp flat lower.
have [A0 [a2 metric]] := @aer_contact_base_metric R m n.
have ap := lt_le_trans (ltr0n R 2) a2.
have [L [t1 [ln tp patch]]] := @aer_patch_count_constants R n m k A0 A0 md kn ap ap.
have [C2 [c2 horizontal]] := @aer_horizontal_scaling R m n.
have [beta [bp bh bm]] := @aer_separation_configuration_exponent R m.
have [Cp [Cb choose]] := aer_lemma_2_7_chart d0 qp md kn ap ap
  (mulr_ge0 (ler0n R 2) kn) (divr_gt0 (ltr01 : (0:R) < 1) (ltr0n R 128)) (ler0n R 100).
have [delta0 [d0p hit]] := @aer_separation_fraction R m A0 ap.
exists delta0; split=> // delta P0 Cmaj /andP[dp dd] pp.
have [short overlap] := hit _ (introT andP (conj dp dd)).
have [C1 [tc [c1 tcp cfg]]] := choose _ dp.
have [D1 [N0 [J1 [d1 n2 jn gain [growth norm order]]]]] :=
  @aer_separation_descent_constants R m P0.
have nn := le_trans (ler0n R 2) n2.
have pos := lt_le_trans ltr01 d1.
have dn := ltW pos.
have [C [t2 [T0 [main high paid signed scales]]]] :=
  @aer_contact_inherited_uniform R n m curved j q k kappa A0 L t1 D1 1
    large ap ln tp lower.
pose loss := @aer_inward_scalar_constant R m k A0 L.
pose A1 := curv+A0*((8+4*q%:R)*L)+1.
pose As := @aer_contact_small_loss R m (1+loss*(1+q%:R)).
pose B0 := C2*(k*4).
pose Cg := @aer_gaussian_error_constant R m n k B0.
pose A2 := @aer_separation_patch_constant R m D1 C1.
pose A3 := Num.max 0 (Cb beta).
have a1 := addr_ge0 (andP (@aer_inward_scalar_cost R m k A0 L ap ln q).2).1 ler01.
have bn := mulr_ge0 (le_trans ler01 c2) (mulr_ge0 kn (ler0n R 4)).
have cg : 0 <= Cg.
  have cn : 0 <= @aer_variation_constant R m k.
    by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n R 4) kn).
  have pos0 := addr_ge0 (mulr_ge0 (ler0n R 6) (ler0n R n)) (ler0n R 18).
  exact (addr_ge0 (addr_ge0 (mulr_ge0 pos0 bn) (mulr_ge0 (ler0n R 4) kn))
    (mulr_ge0 (ler0n R 2) cn)).
have j0 : 0 <= J0 by rewrite /aer_gaussian_transition_constant addr_ge0 ?mulr_ge0 ?ler0n.
have [H0 [hp descend]] :=
  @aer_separation_induction R m d0 q D1 N0 J1 C A1 As Cg kappa J0 P0
    d1 n2 jn gain growth norm main a1 (ltW paid) cg kp j0 (ltW pp) order.
have positive : 0 < A2.
  by rewrite /A2 /aer_separation_patch_constant mulr_gt0 ?divr_gt0 ?sqrtr_gt0
    ?mulr_gt0 ?exprn_gt0 ?ltr0n.
pose low := A0^-1*vol.
have tc0 : 0 < Num.min tc 1 by rewrite lt_min tcp ltr01.
have [B2 [_ coarse]] := @aer_separation_accuracy_uniform R D1 low loss t1 tc q m
  dn tp tcp.
have [B1 [_ fine0]] := @aer_separation_accuracy_uniform R ((10:R)^+m*D1)
  low loss t1 (Num.min tc 1) q m (mulr_ge0 (exprn_ge0 m (ler0n R 10)) dn) tp tc0.
have q1 : (0 < q.-1)%N by rewrite -ltnS prednK.
have [T1 [start schedule]] :=
  @aer_separation_schedule_exists R q.-1 H0 B2 B1 A2 A3 Cmaj N0 J1 k kappa q1 kp.
pose t0 := Num.max T0 T1.
have u0 : T0 <= t0 by rewrite le_max lexx.
have u1 : T1 <= t0 by rewrite le_max lexx orbT.
exists C,t0; split=> //; first exact (lt_le_trans high u0).
apply: (@aer_separation_at_chart R n m curved j q qp k kappa P0 Cmaj delta C t0
  A0 L t1 C1 tc Cp Cb beta D1 N0 J1 H0 B2 B1 C2 t2 (andP md).2 jp kn kp flat
  a2 ln c1 c2 dn nn jn growth dp short overlap bp bh bm positive patch cfg signed descend
  _ _ _ metric horizontal).
- move=> t late; exact (conj (schedule _ (le_trans u1 late)) (scales _ (le_trans u0 late))).
- move=> t late i u idx fixed e.
  have [[_ _ price _] [poly bt _ _] [bound _ _ _] _ _] := schedule _ (le_trans u1 late).
  have t1' := ltW (lt_le_trans high (le_trans u0 late)).
  have [small tiny cost _] := coarse N0 J1 _ t i u nn jn t1' price poly bt bound idx fixed.
  by split.
move=> t late i u idx fixed.
have [[_ _ price _] [poly bt _ _] [_ bound _ _] _ _] := schedule _ (le_trans u1 late).
have t1' := ltW (lt_le_trans high (le_trans u0 late)).
exact (fine0 N0 J1 _ t i u nn jn t1' price poly bt bound idx fixed).
Qed.
End SeparationUniform.
