(** OpenAI (2026), Lemma 2.5. Compare level sets of the
    extended fibre count with those of its real representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

From Federer Require Import PushforwardMeasurableSets.
From OpenAI2026aer Require Import WeightedImage DensityComparison.
From OpenAI2026aer Require Import ScalarError.
From Federer Require Import RealNormUP NormMetric EuclideanHomOperator
  EuclideanLinearJacobian NormCoordinateSystemUP InnerNormInequalities
  BorelRegularMeasureUP RadonMeasureUP EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import CoordinateGradient CoordinateTest CompactCoordinates
  ReferenceArea ChartPullback ChartCount ScalarArea ScalarTests ProjectedRadon ProjectedComparison.

From Federer Require Import MeasureScaleIntegral MeasureNullModification.
From OpenAI2026aer Require Import ProjectedArea ProjectedFinite.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedValue.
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
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (mn : (m <= n)%N).

Variable Xi : E -> J.
Variable D : E -> H.
Variable curved : bool.
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable V : set L -> \bar R.
Hypotheses (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variables (W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Hypothesis chart : is_norm_coordinate_system GN GT S W A phi psi 2%N.
Variables (C : E -> Hom E T) (M0 : T -> Hom T E).
Hypotheses (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C y))
  (dm : forall x, A x -> has_norm_differential NT N A psi x (M0 x)).
Local Notation outer := [set x : Y | NT x < 4].
Variable Q : set Y.
Hypotheses (cq : compact Q) (qa : Q `<=` A) (oq : outer `<=` Q).
Local Notation B0 := (psi @` Q).
Local Notation Z := (psi @` outer).
Local Notation a := (fun x => Jac (M0 x)).
Local Notation rho := (measure_pushforward (phi : X -> Y) (measure_restrict nu B0)).
Local Notation mu := (measure_pushforward (phi : X -> Y) (measure_restrict Ha B0)).
Local Notation f := (aer_chart_count psi (fun y => fine (count y))).

(** Source for [aer_projected_value]: blueprint eq:lt:count-exception.
    The two representatives determine equal reference volumes
    for arbitrary conditions on the count. *)
Theorem aer_projected_value (c : R) (G : set Y) (F0 : \bar R -> Prop) :
  G `<=` outer ->
  measure_scale c mu (G `&` [set x | F0 (count (psi x))]) =
  measure_scale c mu (G `&` [set x | F0 (f x)%:E]).
Proof.
move=> go; rewrite /measure_scale !(@aer_compact_coordinate_mass R m n S W A phi psi chart Q qa Ha).
have cb := aer_chart_compact_image chart cq qa.
have same := aer_projected_count_value tube high mn tensor dh flat integral proper
  cb (aer_projected_patch chart qa) smooth.
have mh := @hausdorff_measure_is_measure R X m.
congr (_ * _)%E; apply: (@measure_null_modification_value R X Ha mh _ _ _ same)=> y nn.
have sy : B0 y -> count y = (fine (count y))%:E by apply: contrapT.
split.
- move=> [x [qx [gx good]] eqy].
  have by' : B0 y by exists x.
  exists x=> //; split=> //; split=> //.
  rewrite /= (aer_chart_count_on _ _ (go x gx)) eqy -(sy by').
  by move: good; rewrite /= eqy.
move=> [x [qx [gx good]] eqy].
have by' : B0 y by exists x.
exists x=> //; split=> //; split=> //.
by move: good; rewrite /= (aer_chart_count_on _ _ (go x gx)) eqy -(sy by').
Qed.
(** Source for [aer_projected_exception]: blueprint eq:lt:scalar-mass.
    Apply the identity to the exceptional volume. *)
Lemma aer_projected_exception (c : R) (G : set Y) (q : nat) :
  G `<=` outer ->
  measure_scale c mu (G `&` [set x | count (psi x) <> (q%:R)%:E]) =
  measure_scale c mu (G `&` [set x | f x <> q%:R]).
Proof.
move=> go; rewrite (aer_projected_value c (fun t => t <> (q%:R)%:E) go).
congr (measure_scale c mu (_ `&` _)); apply/seteqP; split=> x no eq.
- by apply: no; rewrite eq.
exact (no (EFin_inj eq)).
Qed.

(** Source for [aer_projected_majority]: blueprint lt:scalar.
    The majority condition may be stated for the extended count. *)
Lemma aer_projected_majority (c : R) (G : set Y) (q : nat) :
  G `<=` outer ->
  measure_scale c mu (G `&` [set x | count (psi x) = (q%:R)%:E]) =
  measure_scale c mu (G `&` [set x | f x = q%:R]).
Proof.
move=> go; rewrite (aer_projected_value c (fun t => t = (q%:R)%:E) go).
congr (measure_scale c mu (_ `&` _)); apply/seteqP; split=> x eq.
- exact (EFin_inj eq).
by rewrite /= eq.
Qed.
End ProjectedValue.
