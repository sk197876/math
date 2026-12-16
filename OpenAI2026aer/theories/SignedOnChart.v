(** OpenAI (2026), Theorem 3.1. The signed estimate on an interior chart. *)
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
  FluxPlacement ContactCell ContactMeasure LocalisationBackground
  ExcessLocal ExcessParameters SignedExcessRates BandChoice TotalVariation MassVariation ExcessPhysical ExcessProtection ExcessScale SignedNoContact
  SignedUnitTests SignedUnitSplit SignedPhysical SignedStart SignedScales
  SignedExcessRates ContactFarChart CompactCoordinates RealIntegrals.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  RadonMeasureUP DaniellIntegralUP CompactSupportFunctionUP.
From Federer Require Import RealExponentialLaws.
From OpenAI2026aer Require Import SeparationCoordinateTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedOnChart.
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


Variables (curved : bool) (j q : nat) (k kappa Q0 : R).

Local Notation M := ((2:R)^+m).
Local Notation cost := (M+2* M^+2* k^+2).
Local Notation price l := ((l^+m)^-1).
Local Notation laws := (@RealExponential.laws R).
Local Notation start := (@aer_signed_no_contact R n m curved j q k kappa Q0).
Local Notation goal := (@aer_signed_physical R n m curved j q k kappa Q0).

(** Source for [aer_signed_on_chart]: blueprint sx:signed and
    pk:completion. Apply the result of the contact argument
    to the test in the unit chart. The split uses the same
    small density threshold at every point of the chart. *)
Theorem aer_signed_on_chart (t0 : R) :
    (m <= n)%N -> (0 < q)%N -> (2 <= j)%N ->
    0 <= k -> 0 < kappa -> 1 <= Q0 -> cost <= Q0 ->
    start t0 -> exists T1, 1 < T1 /\ goal T1.
Proof.
move=> md qp jp kn kp q1 fee impossible.
destruct (@aer_signed_start R m q k Q0 qp q1) as [r0 [one source]].
destruct (@aer_signed_scales R k kappa kn kp) as [s0 [s1 scales]].
exists (Num.max r0 (Num.max s0 t0)); split; first by rewrite lt_max one.
move=> S U W A K phi psi tube Xi D V P rho p0 h y l t Z DZ
  surface geo chart ow oa convex image ck ka outer narrow reg high ref0 cg dg normal iso
  der var hn height lp l1 parent room late small d F proj tilt wt nu patch back mass.
move: late; rewrite !ge_max=> /andP[rt /andP[st tt]].
have [_ tiny _] := scales t st.
have small0 : k = 0 \/ p0+h <= exp0 (-(kappa* t)).
  by case: small=> [[_ eqn]|large]; [left | right].
have [kl kh] := @aer_signed_local_scales R k kappa p0 h l t kn hn lp parent tiny small0.
have thin z (hz : (U `&` measure_support (@local_varifold_weight R n m U V)) z) :
    k* N (z-point S z) <= 1/16 :=
  le_trans (ler_wpM2l kn (height z hz.1 hz.2)) kh.
destruct (source t rt) as [roof [a [[ap size tight] run]]].
pose coord := fun mu : set X -> \bar R => measure_pushforward (phi : X -> Y) (measure_restrict mu (psi @` K)).
pose unit := @aer_base_inverse R T y l.
pose push := fun mu : set Y -> \bar R => measure_pushforward (unit : Y -> Y) mu.
have [mn [rn [mh [rh tv]]]] := var.
have [[mt [rt0 _]] [[mc [rc _]] _]] :=
  @aer_contact_chart_energy_laws R n m k S U tube Xi D curved V P
    W A K phi psi geo chart ck ka setT (open_borel_set openT).
destruct (@aer_separation_transport_variation R m y l lp (coord nu) (coord Ha)
  rho q%:R mn rn mh rh tv (ler0n R q)) as [m1 [r1 [m2 [r2 tv0]]]].
have [m3 r3] := @aer_separation_transport_radon R m y l lp (coord tilt) mt rt0.
have [m4 r4] := @aer_separation_transport_radon R m y l lp (coord wt) mc rc.
have give := @aer_signed_unit_split R n m k S U tube Xi D curved V P W A K phi psi
  geo chart ck ka q rho var y l lp j a Q0 md qp jp convex reg high ref0 narrow thin
  ap size tight fee.
have charged := @aer_signed_unit_mass R n m k S U tube Xi D curved V W A K phi psi
  chart ka rho y l lp room d mass.
have equal := @aer_signed_total R n m k S U tube Xi D curved V W A K phi psi
  chart ka rho y l room.
have total0 : (@aer_contact_total R Y rho (coord tilt) (coord wt) (cb y (4* l)%R) <= (d* l^+m)%:E)%E by rewrite equal.
apply: (@aer_signed_unit_tests R n m k S U tube Xi D curved V P W A K phi psi
  geo chart ck ka q rho var y l lp Q0 (exp0 (-aer_signed_rate q t)* d)).
move=> w test.
rewrite leNgt; apply/negP=> large.
have pos : (0:R) < q%:R by rewrite ltr0n.
destruct (run l q%:R (push (coord nu)) (push (coord Ha)) (push rho)
  (push (coord tilt)) (push (coord wt)) m1 r1 m2 r2 w lp pos tv0 m3 r3 m4 r4
  charged test give large) as [mu0 [ru0 [budget [da [dom [h0 [E0 [fh rh0 paid hits]]]]]]]].
exact (impossible S U W A K phi psi tube Xi D V P rho p0 h y l t Z DZ
  (@aer_contact_placed_weight R m 0 1 w) h0 E0 surface geo chart ow oa convex image ck ka
  outer narrow reg high ref0 cg dg normal iso der var hn height lp l1 parent room tt
  small total0 roof kl kh mt mc mu0 ru0 budget da dom fh paid hits).
Qed.
End SignedOnChart.
