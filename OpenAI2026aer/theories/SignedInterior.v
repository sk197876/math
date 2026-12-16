(** OpenAI (2026), Theorem 3.1. The interior estimate in the original coordinates. *)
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
  SeparationCoordinateTransport SeparationActionTransfer TotalVariation MassVariation SignedOpenChart ContactGroupCoordinates ContactInteriorRestriction
  ChartRestriction SignedScales SignedPatch SignedPhysical
  InwardOpenSurface InwardOpenVarifold InwardOpenMeasure InwardOpenSigned.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedInterior.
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

Variables (curved : bool) (j q : nat) (k kappa C t0 : R).
Local Notation goal := (@aer_contact_signed_interior R n m curved j q k kappa C).
Local Notation law := (@aer_signed_physical R n m curved j q k kappa C t0).

(** Source for [aer_signed_interior]: blueprint eq:st:gamma
    and eq:sx:signed:conclusion. Cut the compact part
    down to the fourfold ball. Restrict the submanifold
    and the varifold over a neighbourhood of this ball.
    The hypothesis k positive is used to get the upper
    bound on the parent radius. *)
Theorem aer_signed_interior :
    0 < k -> 0 < kappa -> law -> exists T1, 1 < T1 /\ goal T1.
Proof.
move=> kp ep input.
have kn := ltW kp.
have [r0 [one scales]] := @aer_signed_scales R k kappa kn ep.
exists (Num.max r0 t0); split; first by rewrite lt_max one.
move=> S U W A K phi psi tube Xi D V P rho p0 h y l
  surface geo chart ow oa convex image ck ka reg high ref0 metric gauge var hn
  height parent outer F proj nu lp room.
pose Q := cb y (4* l).
have cc := @euclidean_closed_metric_ball_compact R m y (4* l).
have sub := subset_trans room ka.
have placed T1 (late : Num.max r0 t0 <= T1) (small : k = 0 \/ p0+h <= exp0 (-(kappa* T1))) :
    [ /\ t0 <= T1, l <= 1, k*(8* p0) <= 1/6 & p0+h <= exp0 (-(kappa* T1)) ].
  have he : p0+h <= exp0 (-(kappa* T1)).
    by case: small=> // bad; rewrite bad ltxx in kp.
  move: late; rewrite ge_max=> /andP[rt tt].
  have [small1 _ cap] := scales T1 rt.
  have pe := le_trans (ltac:(by rewrite lerDl) : p0 <= p0+h) he.
  split=> //; first exact (le_trans parent (le_trans pe small1)).
  exact (le_trans (ler_wpM2l kn (ler_wpM2l (ler0n R 8) pe)) cap).
suff order : forall sigma, aer_chart_variation S V Q phi psi q sigma ->
    @aer_inward_signed_estimate R m n S nu Ha (proj (aer_tube_tilt tube))
      (proj (@aer_tube_weight R n m S U Xi D curved)) sigma phi psi Q q k kappa C
      (Num.max r0 t0) y l (p0+h).
  exact (@aer_signed_patch R n m k S U tube Xi D curved V P W A K phi psi
    geo chart ka q rho var y l room kappa C (Num.max r0 t0) (p0+h) order lp room).
move=> sigma fresh lp0 full t late budget tiny.
have [_ l1 bound _] := placed t late tiny.
have [D0 [od cv da qd narrow]] := @aer_signed_chart_cut R m A Q p0 k
  oa convex sub outer (lt_le_trans lp parent) kn bound.
pose O := W `&` (phi @^-1` D0).
pose base := S `&` O.
pose U0 := U `&` (point S @^-1` O).
pose V0 := @allard_local_open_restrict R n m U U0 V.
have [op eqn sys] := @aer_contact_group_coordinates R n m S W A phi psi chart D0 od da.
have tube0 := @aer_inward_open_tube R n m S U O k tube op.
have geo0 := @aer_inward_open_selection R n m S U O k tube op V Xi D curved P geo.
have inc : psi @` Q `<=` O.
  by move=> _ [z hz <-]; exact (norm_coordinate_backward_membership sys (qd _ hz)).2.
have var0 := @aer_inward_open_variation R n m S U O k tube V Xi D curved P geo
  Q phi psi q sigma inc fresh.
have bnd := @aer_inward_open_height R n m S U O k tube op V Xi D curved P geo h
  (fun z hz _ => height z hz.1 hz.2).
have reg0 := @aer_contact_group_regular R n m A psi D0 od da j reg.
have ref1 := @aer_contact_interior_reference_restrict R n m A D0 psi k od da ref0.
have [high1 _] := @aer_contact_interior_derivatives R n m A D0 psi j k od da high metric.
have [Z [DZ [cg dg normal iso der]]] := @aer_contact_interior_gauge R n m S O A D0
  psi j k op od da eqn gauge.
apply: (@aer_inward_open_signed R n m S U O k tube op V Xi D curved P geo D0 Q phi psi
  sys cc qd sigma q k kappa C (Num.max r0 t0) y l (p0+h) _ lp0 full t late budget tiny).
move=> lp1 inside u high0 paid small.
have [tu _ _ size] := placed u high0 small.
exact (input base U0 O D0 Q phi psi tube0 Xi D V0 P sigma p0 h y l u Z DZ
  (aer_open_submanifold surface op) geo0 sys op od cv eqn cc qd outer narrow reg0 high1 ref1
  cg dg normal iso der var0 hn (fun z uz sz => bnd z (conj uz sz)) lp1 l1 parent inside tu
  (or_intror size) paid).
Qed.
End SignedInterior.
