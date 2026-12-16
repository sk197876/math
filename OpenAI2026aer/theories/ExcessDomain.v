(** OpenAI (2026), Section 5. The domain of the physical estimates. *)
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

From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  GaussianCutoff ExcessWitness ExcessRun ExcessPath
  ExcessOutput FluxPlacement ContactCell ContactMeasure LocalisationBackground
  ExcessLocal ExcessParameters SignedExcessRates BandChoice TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  RadonMeasureUP DaniellIntegralUP CompactSupportFunctionUP.
From Federer Require Import RealExponentialLaws FlatExponentialPowerBound.
From OpenAI2026aer Require Import SeparationGeometry ChartCoordinates SelectionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessDomain.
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
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation avg := (@aer_contact_average R m (@aer_contact_gaussian R m (16*1))).
Local Notation val0 := (@radon_value R Y).
Local Notation d0 := (n-m)%N.

Local Notation period := (16*1:R).
Local Notation cell := (@aer_contact_cube R m period).
Local Notation YY := [the metricType R of Y].
Local Notation ZZ := [the metricType R of (@metric_subset R YY cell)].
Local Notation inc := (fun z : ZZ => (val z : Y)).
Local Notation G := (@aer_contact_gaussian R m period).

Variables (curved : bool) (j q : nat) (k kappa : R)
  (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
  (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H)
  (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l T0 : R)
  (Z : T -> ZV) (DZ : T -> Hom T ZV).
Local Notation Z1 := (fun x => adj (Z (phi x))).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support weight).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_excess_domain]: blueprint sx:inherited
    and ex:initialization. The compact part of the chart
    is fixed. The centre, radius and threshold can vary. *)
Record aer_excess_domain : Prop := {
  aer_excess_domain_surface : @is_euclidean_submanifold R n m j S;
  aer_excess_domain_tube : aer_selection_tube k S Xi D curved V P;
  aer_excess_domain_chart : is_norm_coordinate_system GN GT S W A phi psi 2%N;
  aer_excess_domain_ambient : open W;
  aer_excess_domain_open : open A;
  aer_excess_domain_convex : is_inner_convex A;
  aer_excess_domain_image : psi @` A = S;
  aer_excess_domain_compact : compact K;
  aer_excess_domain_inside : K `<=` A;
  aer_excess_domain_outer : K `<=` cb 0 (4* p0);
  aer_excess_domain_width : forall z, A z -> k*NT z <= 1/6;
  aer_excess_domain_regular : norm_class GT GN A psi j;
  aer_excess_domain_high : cls A psi j k;
  aer_excess_domain_reference : aer_contact_interior_reference A psi k;
  aer_excess_domain_gauge : norm_class GT gz A Z (j-2)%N;
  aer_excess_domain_derivative : is_norm_class_one_field NT oz A Z DZ;
  aer_excess_domain_normal : forall x, A x ->
    range (Z x) = inner_normal_cone N B S (psi x);
  aer_excess_domain_isometry : forall x, A x ->
    forall v w, B (Z x v) (Z x w) = BZ v w;
  aer_excess_domain_connection : forall x, A x -> forall u v,
    N (DZ x u v) <= k*NT u*NZ v /\
    NZ (adj (Z x) (DZ x u v)) <= k^+2*NT x*NT u*NZ v;
  aer_excess_domain_variation : aer_chart_variation S V K phi psi q rho;
  aer_excess_domain_height : 0 <= h;
  aer_excess_domain_support : forall x, U x -> measure_support weight x ->
    N (x-p x) <= h;
  aer_excess_domain_radius : 0 < l;
  aer_excess_domain_unit : l <= 1;
  aer_excess_domain_parent : l <= p0;
  aer_excess_domain_room : cb y (4* l) `<=` K;
  aer_excess_domain_small : (curved = false /\ k=0) \/ p0+h <= exp0 (-(kappa*T0))
}.

Hypothesis domain : aer_excess_domain.

(** Source for [aer_excess_domain_frame]: blueprint st:frame-class.
    The adjoint of the inherited gauge gives a frame on
    the entire image. *)
Theorem aer_excess_domain_frame :
    0 <= k -> (curved = false -> k = 0) ->
    exists D1, aer_selection_frame S curved W Z1 D1 (2*k) S.
Proof.
move=> kn flat.
have chart := aer_excess_domain_chart domain.
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
exact (@aer_separation_normal_bounds R n m S W A phi psi C0 M0 k chart dc dm
  kn (aer_excess_domain_reference domain) (aer_excess_domain_width domain)
  Z DZ curved flat (aer_excess_domain_image domain) (aer_excess_domain_derivative domain)
  (aer_excess_domain_normal domain) (aer_excess_domain_isometry domain)
  (fun x ax u v => (aer_excess_domain_connection domain ax u v).1)).
Qed.

(** Source for [aer_excess_domain_thin]: blueprint sx:inherited.
    A single smallness condition controls the support
    height and the working radius. *)
Theorem aer_excess_domain_thin :
    0 <= k -> 16*k <= kappa*T0 ->
    k* l <= 1 /\ forall x, supp x -> k*N (x-p x) <= 1/16.
Proof.
move=> kn wide.
have hp := aer_excess_domain_height domain.
have lp := aer_excess_domain_radius domain.
have top := aer_excess_domain_parent domain.
have bound : k*(p0+h) <= 1/16.
  case: (aer_excess_domain_small domain)=> [[_ ->]|size]; first by rewrite mul0r; lra.
  apply: (le_trans (ler_wpM2l kn size)).
  rewrite real_exponential_negative_inverse ler_pdivrMr ?(real_exponential_positive laws) //.
  by have := real_exponential_tangent laws (kappa*T0); lra.
split.
- have le : l <= p0+h by lra.
  by have := le_trans (ler_wpM2l kn le) bound; lra.
move=> x [ux sx].
have le := aer_excess_domain_support domain ux sx.
apply: (le_trans _ bound); apply: (ler_wpM2l kn); lra.
Qed.
End ExcessDomain.
