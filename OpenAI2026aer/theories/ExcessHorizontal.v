(** OpenAI (2026), Section 5. The unit chart for the horizontal test. *)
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
From Federer Require Import RealExponentialLaws.
From OpenAI2026aer Require Import SeparationGeometry ChartCoordinates SelectionLaws.
From OpenAI2026aer Require Import ExcessDomain GaussianCoordinates
  HorizontalScaling SeparationCoordinateTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessHorizontal.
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


Local Notation unit := (@aer_base_inverse R T).
Local Notation dil := (@aer_base_dilation R T).
Local Notation horizontal := (T -> Hom T E)%type.
Local Notation inverse := (E -> Hom E T)%type.
Local Notation reverse := (T -> Hom E T)%type.
Local Notation gs := (@euclidean_rectangular_adjoint R m n).

(** Source for [aer_excess_horizontal]: blueprint eq:lt:gaussian
    and eq:ex:bank. Keep the compact patch after dilation,
    including its part outside the ball of radius four. *)
Definition aer_excess_horizontal (C2 : R) :=
  forall (curved : bool) (j q : nat) (k kappa : R)
    (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l T0 : R)
    (Z : T -> ZV) (DZ : T -> Hom T ZV),
  let K0 : set Y := (unit y l : Y -> Y) @` K in
  (2 <= j)%N -> 0 <= k ->
  @aer_excess_domain R n m curved j q k kappa S U W A K
    phi psi Xi D V P rho p0 h y l T0 Z DZ ->
  exists (C : inverse) (M E0 : horizontal) (F : reverse),
    aer_gaussian_chart S W (dil y l @^-1` A) K0
      (unit y l \o phi) (psi \o dil y l) C M E0 F l (C2*(k*(4* p0))).

(** Source for [aer_excess_horizontal_exists]: blueprint
    eq:st:chart-bound. The isometry used to control
    the slope belongs to the inherited chart. *)
Theorem aer_excess_horizontal_exists :
    exists C2, 1 <= C2 /\ aer_excess_horizontal C2.
Proof.
have [C2 [c2 build]] := @aer_horizontal_scaling R m n.
exists C2; split=> // curved j q k kappa S U W A K phi psi tube Xi D V P rho
  p0 h y l T0 Z DZ K0 jp kn.
move=> [surface geo chart ow oa convex image ck ka outer narrow reg high reference
  cg dg normal iso deriv var hn height lp l1 parent room small].
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
have [cz maps _] := @aer_separation_transport_domain R m y l lp K ck room.
have inside : dil y l @` K0 `<=` K by rewrite /K0 maps.
have sub := subset_trans inside ka.
have [I [unit0 norm close slope]] := @aer_separation_horizontal_bounds R n m
  A K psi M0 j k p0 dm jp kn convex reg high reference narrow ka outer.
have norm0 z (hz : (dil y l @` K0) z) := norm z (inside _ hz).
have near z (hz : (dil y l @` K0) z) := close z (inside _ hz).
have [E0 sys] := build S W A phi psi C0 M0 y l k p0 I K0 chart
  (aer_tube_manifold tube) ow cm dc dm lp parent kn cz sub unit0 norm0 near slope.
eexists; eexists; exists E0; eexists; exact sys.
Qed.
End ExcessHorizontal.
