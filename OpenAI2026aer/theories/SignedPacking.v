(** OpenAI (2026), Theorem 3.1. The contradiction at a contact. *)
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
  ExcessLocal ExcessParameters SignedExcessRates BandChoice TotalVariation MassVariation GridFromPath GridObstruction ExcessOutput ExcessApplication
  ExcessBandChoice SignedNoContact SignedPlaced.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  RadonMeasureUP DaniellIntegralUP CompactSupportFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedPacking.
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

Variables (L2 C C0 c0 c : R) (N0 : nat) (eps b0 t0 : R) (k0 : nat).
Local Notation route := (@aer_grid_from_path R n m curved j q.+1 k
  L2 C C0 c0 Q0 k0 eps b0).
Local Notation use0 := (@aer_excess_application R n m curved j q.+1 k kappa
  Q0 C C0 c0 L2 c N0 eps t0).
Local Notation goal := (@aer_signed_no_contact R n m curved j q.+1 k kappa Q0).

(** Source for [aer_signed_packing]: blueprint pk:completion and
    eq:pk:all-contact-bound. Choose the bands independently
    of the contact. At the point supplied by the packing
    argument the traversal from Section 5 is impossible. *)
Theorem aer_signed_packing :
    (0 < m)%N -> 0 <= k -> 0 < eps <= 1/80 -> 1 <= Q0 -> route -> use0 ->
    exists T1, 1 < T1 /\ goal T1.
Proof.
move=> mp kn ep q1 rule apply0.
destruct (@aer_grid_obstruction R n m curved j q k L2 C C0 c0 Q0 eps b0 k0
  mp ep q1 rule) as [r0 [one forbid]].
destruct (@aer_excess_band_choice R N0 eps q c (andP ep).1) as [s0 [s1 choose]].
exists (Num.max r0 (Num.max s0 t0)); split; first by rewrite lt_max one.
move=> S U W A K phi psi tube Xi D V P rho p0 h y l t Z DZ w h0 E0
  surface geo chart ow oa convex image ck ka outer narrow reg high ref0 cg dg normal iso
  der var hn height lp l1 parent room late small
  d f0 r eta Z1 F proj coord tilt cost nu total unit push place action tau mu bg source
  mass roof0 kl kh mt mc mtau rtau paid da tv fh budget hits.
move: late; rewrite !ge_max=> /andP[rt /andP[st tt]].
have [bands [spaced single]] := choose _ st.
have thin z (hz : (U `&` measure_support (@local_varifold_weight R n m U V)) z) :
    k* N (z-point S z) <= 1/16 :=
  le_trans (ler_wpM2l kn (height z hz.1 hz.2)) kh.
have [fm null cap] := @aer_signed_placed R m tau d mtau rtau paid.
have bound z (az : A z) u v := (der z az u v).1.
destruct (forbid t rt bands c (eps/2) spaced roof0 S U W A K phi psi tube Xi D V
  P rho y l Z DZ h0 E0 w source bg geo chart ow oa convex image ck ka narrow
  reg high ref0 dg normal iso bound var thin lp l1 kl room mt mc fm fh null cap
  budget hits) as [x [s [v [hit near control out]]]].
destruct (apply0 S U W A K phi psi tube Xi D V P rho p0 h y l t Z DZ
  bands w x s v surface geo chart ow oa convex image ck ka outer narrow reg high
  ref0 cg dg normal iso der var hn height lp l1 parent room tt small mass mtau rtau paid
  da tv hit near control spaced single) as [i [iq give]].
exact (out _ iq give).
Qed.
End SignedPacking.
