(** OpenAI (2026), Lemma 8.1. Uniform bounds for the corrected frame. *)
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
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  BaseDistance InwardChartRadius InwardTangent InwardAffine InwardOpenChart
  InwardSignedCentre InwardHigher.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP InnerNormedTopology
  EuclideanClosedSupportTubeNorm.
From Federer Require Import TensorUP Bilinear RealNormUP NormRegularityOperations
  NormDifferentialLocal NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws
  InnerNormInequalities NormOperatorNormUP ContinuousOperatorUP
  EuclideanRectangularAdjoint NormalConeUP.
From OpenAI2026aer Require Import InwardGaugeLipschitz InwardGaugeExponential
  InwardGaugeSkew InwardGaugeRotation InwardGaugeConnection InwardCellCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeEstimate.
Variables (R : realType) (n m j : nat).
Local Notation c := (n-m)%N.
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R c).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R c).
Local Notation B := (@euclidean_inner_product R n).
Local Notation BZ := (@euclidean_inner_product R c).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation H := (Hom Z Z).
Local Notation ZV := (Hom Z V).
Local Notation O := (@euclidean_operator_norm R c c).
Local Notation G := (@euclidean_operator_norm_is_norm R c c).
Local Notation oz := (@euclidean_operator_norm R c n).
Local Notation gz := (@euclidean_operator_norm_is_norm R c n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c n)).
Local Notation opp := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c c)).
Local Notation adj := (@euclidean_rectangular_adjoint R c n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id Z)).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (inner_metric_space hA).
Local Notation Nor S y := (inner_normal_cone N B S y).
Variable L : R.
Hypotheses (lp : 1 <= L) (jp : (1 <= j-2)%N).


(** Source for [aer_inward_gauge_estimate]: blueprint st:centre,
    eq:st:frame-class and eq:st:gauge-bound. The constants for
    the exponential may be chosen before the chart and its
    centre once the bounds for the old frame are fixed. *)
Theorem aer_inward_gauge_estimate :
  exists d K, 0 < d /\ 1 <= K /\
  forall (A : set Y) (S : set X) (psi : T -> V)
    (F : T -> ZV) (D : T -> Hom T ZV) (k : R),
  A 0 -> (forall x, A x -> NT x < d) -> K <= k ->
  norm_class GT gz A F (j-2)%N ->
  (forall x, A x -> has_norm_differential NT oz A F x (D x)) ->
  (forall x, A x -> range (F x) = Nor S (psi x)) ->
  (forall x, A x -> forall v w, B (F x v) (F x w) = BZ v w) ->
  (forall x, A x -> forall u, oz (D x u) <= L * NT u) ->
  (forall x, A x -> oz (F x-F 0) <= L * NT x /\
    forall u, oz (D x u-D 0 u) <= L * NT x * NT u) ->
  aer_inward_normal_gauge S A psi j k.
Proof.
have [E [DE [U [a ex]]]] := @aer_inward_exponential_exists R c.
pose B1 := L+U*L.
pose B2 := L+L^+2+2*U*L^+2.
pose K := Num.max 1 (Num.max B1 B2).
have ll := lt_le_trans ltr01 lp.
have kp : 1 <= K by rewrite /K le_max lexx.
exists (a/L),K; split; first exact (divr_gt0 ex.2.2.2.2.1 ll).
split=> // A S psi F D k zero inside kk reg diff span orth high close.
have [M [neg skew small]] := @aer_inward_negative_connection R m n c A F 0
  (D 0) orth (diff _ zero) zero.
have bound u := le_trans (small u) (high _ zero u).
have near x (ax : A x) : O (M x) < a.
  have nx := inside _ ax.
  rewrite ltr_pdivlMr // mulrC in nx.
  exact (le_lt_trans (bound x) nx).
have [cy [DY [dy formula]]] := @aer_inward_rotated_class R m n c A F D E DE M U a L
  ex lp bound diff _ jp reg.
exists (fun x => hom_comp (F x) (E (M x))),DY; split=> //.
- move=> x ax.
  by rewrite (@aer_inward_rotated_range R m n c F E DE M U a ex skew x) (span x ax).
- move=> x ax; exact (@aer_inward_rotated_pairing R m n c F E DE M U a ex skew x (orth x ax)).
move=> x ax u v; rewrite (formula x ax).
have [first second] := @aer_inward_rotated_bound R m n c A F D E DE M U a L
  ex skew orth zero neg lp bound near high close x u v ax.
have vn := inner_norm_nonnegative hZ v.
have un := inner_norm_nonnegative hA u.
have xn := inner_norm_nonnegative hA x.
have k1 : B1 <= K by rewrite /K !le_max lexx orbT.
have k2 : B2 <= K by rewrite /K !le_max lexx !orbT.
have top := le_trans kp kk.
have k3 : k <= k^+2 by rewrite expr2; exact (ler_peMr (le_trans ler01 top) top).
split.
- exact (le_trans first (ler_wpM2r vn (ler_wpM2r un (le_trans k1 kk)))).
exact (le_trans second (ler_wpM2r vn (ler_wpM2r un (ler_wpM2r xn
  (le_trans k2 (le_trans kk k3)))))).
Qed.
End InwardGaugeEstimate.
