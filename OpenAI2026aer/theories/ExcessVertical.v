(** OpenAI (2026), Section 5. The unit chart for the vertical test. *)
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
From Federer Require Import TensorUP NormOperatorNormUP NormDifferentialLocal.
From OpenAI2026aer Require Import ExcessDomain GaussianCoordinates
  HeightFrame HeightGauge NormalFrame NormalFrameDual NormalFrameTransfer
  NormalCoordinateFrame SeparationCoordinateTransport ExcessChartFrame
  ExcessChartCost ExcessNormalFields ShapeTrace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessVertical.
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

Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation nu := (measure_pushforward p weight).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` K))).
Local Notation tilt := (coord (proj (aer_tube_tilt tube))).
Local Notation ref := (coord (proj (@aer_tube_weight R n m S U Xi D curved))).
Local Notation tot := (@aer_contact_total R Y rho tilt ref).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation dil := (@aer_base_dilation R T y l).
Local Notation push u := (measure_pushforward (unit : Y -> Y) u).
Local Notation price := ((l^+m)^-1).
Local Notation place u := (@aer_contact_placed_measure R m 0 1 price (push u)).
Local Notation tau := (place tot).
Local Notation mu := (@aer_flux_placed R m y l tot).
Local Notation back := (@aer_flux_return R m y l).
Local Notation g := (aer_height_coordinates S Z1).
Local Notation support := (psi @` K).
Local Notation patch := (cb 0 (4*1)%R).
Local Notation domain := (@aer_excess_domain R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ).

Local Notation A1 := (dil @^-1` A).
Local Notation K1 := ((unit : Y -> Y) @` K).
Local Notation phi1 := (unit \o phi).
Local Notation psi1 := (psi \o dil).
Local Notation ZH := (Hom E Z0).
Local Notation ZN := (@euclidean_operator_norm R n d0).
Local Notation frame := (@aer_normal_frame_constant R).
Local Notation I0 := (fun x => Z (phi x)).
Local Notation tau0 := (@allard_finite_tangent_projector R n m S).
Local Notation Id := (hom_of_linear (linear_id E)).
Variables (C : E -> Hom E T) (M E0 : T -> Hom T E) (F1 : T -> Hom E T) (d : R).
Local Notation sys := (aer_gaussian_chart S W A1 K1 phi1 psi1 C M E0 F1 l d).

(** Source for [aer_excess_vertical]: blueprint eq:st:gauge-bound
    and eq:ex:moment-derivative. Return the original
    physical height variable, the derivatives used in
    the first variation and the connection estimate
    after the change of scale. *)
Theorem aer_excess_vertical :
    0 <= k -> (curved = false -> k = 0) -> domain -> sys ->
    S `<=` W /\
    (forall x, S x -> forall u, I0 x (Z1 x u) = (Id-tau0 x) u) /\
    exists (w : R) (D1 : E -> Hom E ZV) (D2 : E -> Hom E ZH),
      [ /\ frame w * l <= frame k * p0,
        is_norm_class_one_field N oz W I0 D1,
        is_norm_class_one_field N ZN W Z1 D2,
        aer_normal_frame S W K1 psi1 curved Z1 (frame w) I0 D1 &
        aer_height_gauge S K1 psi1 l curved Z1 D2 (frame w) ].
Proof.
move=> kn flat geom chart.
have lp := aer_excess_domain_radius geom.
have geo := aer_excess_domain_chart geom.
have image := aer_excess_domain_image geom.
have normal := aer_excess_domain_normal geom.
have iso := aer_excess_domain_isometry geom.
have der := aer_excess_domain_connection geom.
have surface := aer_tube_manifold tube.
split.
- move=> x sx; rewrite -image in sx.
  have [v av <-] := sx; exact (norm_coordinate_backward_membership geo av).2.
split.
- move=> x sx u; rewrite -image in sx.
  have [v av eqn] := sx.
  have sy := (norm_coordinate_backward_membership geo av).1.
  have id := @aer_excess_chart_projection R m n S A psi d0 Z normal iso surface v av sy u.
  by rewrite aer_tangent_planeE in id; rewrite -eqn (norm_coordinate_cancel geo av).
have [w [wn kw wr frame0]] := @aer_excess_frame_rate R k p0 l kn lp
  (aer_excess_domain_parent geom).
have size v (kv : K1 v) : NT (dil v) <= 4* p0.
  have inside : K (dil v).
    by move: kv=> [z kz <-]; rewrite (aer_base_inverseK y lp).
  have le : mdist (0:Y) (dil v) <= 4* p0 := aer_excess_domain_outer geom inside.
  by rewrite metric_sym inner_metric_distanceE subr0 in le.
have [DG local0] := @aer_excess_chart_frame R m n S A K1 psi y l k d0 curved Z DZ
  p0 w lp (aer_gaussian_domain chart) flat wr kw size (aer_excess_domain_derivative geom)
  normal iso (fun z az u v => (der z az u v).1) (fun z az u v => (der z az u v).2).
have full := @aer_excess_normal_fields R m n S W A1 K1 phi1 psi1 C M E0 F1 l d
  chart d0 curved surface w (fun z => Z (dil z)) DG wn local0.
have eqn : (fun x => Z (dil (phi1 x))) = I0.
  by apply: funext=> x; rewrite /comp (aer_base_inverseK y lp).
have dual : (fun x => adj (Z (dil (phi1 x)))) = Z1.
  by apply: funext=> x; rewrite /comp (aer_base_inverseK y lp).
rewrite dual eqn in full.
have [a1 a2 a3 a4] := full.
exists w; eexists; eexists; split; [exact frame0|exact a1|exact a2|exact a3|exact a4].
Qed.
End ExcessVertical.
