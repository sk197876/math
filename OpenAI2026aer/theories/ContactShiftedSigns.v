(** OpenAI (2026), proof of Proposition 4.3.
    Move the centred estimate to a cell of a separated group. *)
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
  InwardSignedEstimate ChartVariation InwardAverage InwardRecentre
  InwardAffine InwardRecentreMass InwardOpenChart.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP MeasureRestriction.
From OpenAI2026aer Require Import InwardShiftedVariation InwardHigher InwardSignedCentre
  InwardVerticalSigned InwardOpenSurface InwardOpenVarifold InwardOpenMeasure
  InwardOpenSigned ChartRestriction.
From Federer Require Import NormalConeUP TangentConeUP.
From OpenAI2026aer Require Import InwardShiftedSigns ContactSignedCentre ContactVerticalSigned.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactShiftedSigns.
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
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (z : Y) (I G : Hom T T) (l : R).
Hypotheses (change : @aer_inward_change R T NT I G) (lp : 0 < l).
Local Notation loc := (aer_inward_affine z I).
Local Notation inv := (aer_inward_inverse z G).
Local Notation f := (fun x => psi (loc x)).
Local Notation g := (fun y => inv (phi y)).
Local Notation wide := (ob z (5* l)).
Local Notation ball := (ob 0 (33* l/8)).
Local Notation K := (cb 0 (41* l/10)).
Local Notation bar := (cb 0 (4* l)).
Local Notation W0 := (W `&` (g @^-1` ball)).
Local Notation base := (S `&` W0).
Hypothesis room : wide `<=` Q.
Local Notation leg := (@aer_inward_shifted_ball R m z I G l change lp).
Local Notation region := (@aer_inward_shifted_surface R m n S W A phi psi chart
  z I G l change lp (subset_trans room qa)).
Variables (j q : nat) (k1 kappa C t0 b : R).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j)
  (iso : forall v, N (M0 z (I v)) = NT v).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Hypotheses (diff : cls ball f j k1) (gauge : aer_inward_normal_gauge S ball f j k1).
Local Notation O := (U `&` (p @^-1` W0)).
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation carrier := (U `&` measure_support weight).
Hypotheses (kk : k <= k1) (bn : 0 <= b) (small : 2*k1*b < 1)
  (height : forall x, carrier x -> (psi @` wide) (p x) -> N (x-p x) <= b).
Local Notation signed := (@aer_inward_signed_estimate R m n S nu Ha (proj tilt) (proj ref)).
Hypothesis centre : @aer_contact_signed_centre R n m curved j q k1 kappa C t0.

(** Source for [aer_contact_shifted_signs]: blueprint
    eq:ct:child-parameter and eq:sx:signed:physical. If both
    curvature bounds vanish the original tube already suffices.
    For a positive bound use the vertical restriction. *)
Theorem aer_contact_shifted_signs sigma :
  aer_chart_variation S V K g f q sigma ->
  signed sigma g f K q k1 kappa C t0 0 l (l+b).
Proof.
move=> var.
have [cv op ck kb _] := leg.
have [ow _ image ch0] := region.
have tube0 := @aer_inward_open_tube R n m S U W0 k tube ow.
have geo0 := @aer_inward_open_selection R n m S U W0 k tube ow V Xi D curved P geo.
have inc : f @` K `<=` W0.
  move=> _ [x kx <-]; exact (norm_coordinate_backward_membership ch0 (kb _ kx)).2.
have var0 := @aer_inward_open_variation R n m S U W0 k tube V Xi D curved P geo
  K g f q sigma inc var.
have high := @aer_inward_open_height R n m S U W0 k tube ow V Xi D curved P geo b
  (@aer_inward_shifted_height R n m k S U tube V W A Q phi psi chart qa z I G l
    change lp room b height).
have local0 := @aer_inward_shifted_class R m n S W A phi psi chart z I G l change lp
  (subset_trans room qa) j reg.
have [_ [M1 [_ _ dm1 _ iso1]]] := @aer_inward_shifted_derivative R m n S W A phi psi chart
  z I G l change lp (subset_trans room qa) M0 dm iso.
have origin : ball 0 by rewrite /metric_open_ball /= mdistxx divr_gt0 // mulr_gt0.
have first : exists M : Hom T E, has_norm_differential NT N ball f 0 M /\
    forall v, N (M v) = NT v by exists (M1 0); split=> //; exact (dm1 _ origin).
have normals := @aer_inward_shifted_normals R n m S W A Q phi psi chart qa
  z I G l change lp room j k1 gauge.
apply: (@aer_inward_open_signed R n m S U W0 k tube ow V Xi D curved P geo ball K g f ch0 ck kb
  sigma q k1 kappa C t0 0 l (l+b)).
case: (eqVneq k k1)=> [eq|ne].
- have centre0 : @aer_contact_signed_centre R n m curved j q k kappa C t0
    by rewrite eq.
  have diff0 : cls ball f j k by rewrite eq.
  have gauge0 : aer_inward_normal_gauge base ball f j k by rewrite eq.
  rewrite -eq.
  apply: (centre0 base O W0 ball K g f tube0 Xi D V0 P sigma l b
    (aer_open_submanifold surface ow) geo0 ch0 ow op cv image ck kb
    local0 diff0 first gauge0 var0 bn).
  by move=> x ox sx; exact (@high x (conj ox sx)).
have strict : k < k1 by rewrite lt_neqAle ne.
have kp := le_lt_trans (aer_tube_curvature tube) strict.
exact (@aer_contact_vertical_centre R n m base O k k1 tube0 kp kk V0 Xi D curved P geo0
  b small high W0 ball K g f ch0 ck kb sigma q kappa C t0 l j centre
  (aer_open_submanifold surface ow) ow op cv image local0 diff first
  normals var0 bn).
Qed.
End ContactShiftedSigns.
