(** OpenAI (2026), Theorem 3.1. The measures in unit coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward MeasureRestriction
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

From Federer Require Import CompactSupportFunctionUP CompactSupportFunctionLattice
  MeasureBasic RadonMeasureUP RadonCompactScalarIntegral RealSubsetIntegralGraph
  MeasureSubsetIntegral RealExponentialLaws.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  SeparationCoordinateTransport SeparationActionTransfer TotalVariation MassVariation ChartCoordinates InwardChartMass InwardAverage WeightedImage SignedValues
  ContactFarChart CompactCoordinates SeparationUnitBall ProjectedBorel.
From Federer Require Import MeasureIntegralUniqueness TopologicalBorel
  BorelFamilyBasic.
From OpenAI2026aer Require Import ProjectedArea ProjectedRadon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedUnitTests.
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
Local Notation log0 := (@RealExponential.logarithm R).

Local Notation laws := (@RealExponential.laws R).
Local Notation val0 := (@radon_value R Y).
Local Notation measure := (set Y -> \bar R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation act := (@aer_contact_combination R Y).
Local Notation total := (@aer_contact_total R Y).
Local Notation d0 := (n-m)%N.

Variable k : R.
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A).
Local Notation patch := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation pos := (fun x : bundle U => pt (set_val x)).
Local Notation nu := (measure_pushforward p weight).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation P0 := (coord (proj tilt)).
Local Notation P1 := (coord (proj ref)).
Local Notation M0 := (coord nu).
Local Notation M1 := (coord Ha).
Variables (q : nat) (rho : measure).
Hypothesis var : aer_chart_variation S V Q phi psi q rho.
Variables (y : Y) (l : R).
Local Notation cell := (cb y (4* l)).
Local Notation patch0 := (psi @` cell).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation push u := (measure_pushforward (unit : Y -> Y) u).
Local Notation price := ((l^+m)^-1).
Local Notation test := (@aer_inward_signed_weight R Y).
Local Notation action := (aer_corrected_excess S nu Ha q%:R (proj tilt)).
Local Notation tau := ((rho cell+(proj tilt patch0+proj ref patch0))%E).
Hypotheses (lp : 0 < l) (room : cell `<=` Q).

(** Source for [aer_signed_unit_mass]: blueprint eq:sx:signed:smallness.
    At the physical scale the tilt and curvature terms
    are evaluated on the image of the fourfold ball. *)
Lemma aer_signed_unit_mass (d : R) :
    (tau <= (d* l^+m)%:E)%E ->
    (price%:E * total (push rho) (push P0) (push P1) (cb 0%R (4*1)%R) <= d%:E)%E.
Proof.
move=> size; rewrite [4*1]mulr1.
apply: (@aer_separation_unit_mass R m y l lp rho P0 P1 d).
by rewrite /aer_contact_total !(aer_compact_coordinate_mass chart qa) (setIidr room) -addeA.
Qed.

(** Source for [aer_signed_unit_values]: blueprint eq:st:ML.
    The factor two multiplies the mass excess only. *)
Lemma aer_signed_unit_values (w : Y -> R) (a b C : R) :
    action (back w) a -> int (proj ref) (back w) b ->
    act M0 M1 P0 P1 P0 q%:R C 0 w = a-C* b.
Proof.
have [C1 [M [_ cm dc dm]]] := aer_chart_derivatives chart.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
have [mn [mm [bn [bm _]]]] :=
  @aer_inward_patch_measures R m n S W A phi psi chart C1 M cm dc dm
    U k tube V Q P cq qa integral proper smooth.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X)
  (aer_chart_compact_image chart cq qa)).
have cf : continuous F := aer_projected_continuous smooth.
have price0 (u : bundle U -> R) (un : forall z, 0 <= u z) :=
  @aer_weighted_image_measure R (bundle U) X V integral.1.1 F u un.
have measurable (u : bundle U -> R) (un : forall z, 0 <= u z) :=
  @aer_weighted_image_borel R (bundle U) X V integral.1.1 integral.1.2 F cf u un _ bp.
have tn := aer_tube_tilt_nonnegative tube.
have rn := @aer_tube_weight_nonnegative R n m S U Xi D curved.
have sub : patch `<=` S.
  by move=> _ [z qz <-]; exact (norm_coordinate_backward_membership chart (@qa _ qz)).1.
exact (@aer_signed_values R n m S Q phi psi nu Ha (proj tilt) (proj ref)
  mn mm (price0 _ tn) (price0 _ rn) (@bn _ bp) (@bm _ bp)
  (measurable _ tn) (measurable _ rn) sub q%:R C w a b).
Qed.

(** Source for [aer_signed_unit_tests]: blueprint eq:sx:signed:conclusion.
    The same volume factor normalises all the measures. *)
Theorem aer_signed_unit_tests (C z : R) :
  (forall w, test 0 1 w ->
    price* act (push M0) (push M1) (push P0) (push P1) (push P0) q%:R C 0 w <= z) ->
  forall w a b, test y l w -> action (back w) a ->
    int (proj ref) (back w) b -> a-C* b <= z* l^+m.
Proof.
move=> estimate w a b test0 ia ib.
have [mn [rn [mh [rh tv]]]] := var.
have [[mp [rp _]] [[mc [rc _]] _]] :=
  @aer_contact_chart_energy_laws R n m k S U tube Xi D curved V P
    W A Q phi psi geo chart cq qa setT (open_borel_set openT).
rewrite -(aer_signed_unit_values C ia ib).
exact (@aer_separation_unit_action R m y l lp M0 M1 P0 P1 P0 q%:R C 0
  mn rn mh rh mp rp mc rc mp rp z estimate w test0).
Qed.
End SignedUnitTests.
