(** OpenAI (2026), proof of Proposition 4.3.
    Increase the common bound for the derivatives while
    retaining the prescribed curvature charge. *)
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
  InwardSignedEstimate InwardOpenSurface InwardOpenVarifold InwardOpenImage
  InwardOpenMeasure.

From OpenAI2026aer Require Import InwardVerticalTube InwardVerticalMeasure
  InwardHigher InwardSignedCentre ChartVariation ShapeTrace TiltBlock.
From Federer Require Import InnerConvex.
From OpenAI2026aer Require Import ContactSignedCentre.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactVerticalSigned.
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
Variables (S U : set X) (k k1 : R).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation z := (fun x : X => x-p x).
Local Notation O := (U `&` [set x | 2*k1*N (z x) < 1]).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation L0 := (@metric_subset R GB (pt @^-1` O)).
Local Notation pos := (fun v : L => pt (set_val v)).
Local Notation pos0 := (fun v : L0 => pt (set_val v)).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (kp : 0 < k1) (kk : k <= k1).
Variable V : set L -> \bar R.
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Local Notation carrier := (U `&` measure_support mu).
Local Notation carrier0 := (O `&` measure_support mu0).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.
Variables (b : R).
Hypotheses (small : 2*k1*b < 1) (height : forall x, carrier x -> N (z x) <= b).
Local Notation geo0 := (@aer_inward_vertical_selection
  R n m S U k k1 tube kp kk V Xi D curved P geo b small height).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation F := (fun z : L => p (pos z)).
Local Notation F0 := (fun z : L0 => p (pos0 z)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation proj0 w := (measure_pushforward F0 (measure_with_density V0 (real_total_integrand w))).
Local Notation i := (@aer_inward_vertical_embed R n m S U k1).
Local Notation nu := (measure_pushforward p mu).
Local Notation nu0 := (measure_pushforward p mu0).
Local Notation B0 := (@aer_inward_vertical_tube R n m S U k k1 tube kp kk).
Local Notation same := (@aer_inward_vertical_weight
  R n m S U k k1 kp V Xi D curved P geo b small height).
Variables (W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (ck : compact K) (ka : K `<=` A).
Local Notation patch := (psi @` K).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation tilt0 := (aer_tube_tilt B0).
Local Notation wt := (@aer_tube_weight R n m S U Xi D curved).
Local Notation wt0 := (@aer_tube_weight R n m S O Xi D curved).
Local Notation old := (@aer_inward_signed_estimate R m n S nu Ha (proj tilt) (proj wt)).
Local Notation fresh := (@aer_inward_signed_estimate R m n S nu0 Ha (proj0 tilt0) (proj0 wt0)).
Variables (sigma : set Y -> \bar R) (Q : nat) (kappa C t0 l : R).
Local Notation cell := (@metric_closed_ball R Y 0 (4* l)).

(** Source for [aer_contact_vertical_signed]: blueprint eq:ct:child-parameter
    and eq:sx:signed:conclusion. The projection is the same on
    both tubes and the support lies in the smaller tube. As in
    [aer_inward_vertical_signed], all the charges agree. This
    also preserves the vanishing charge for a plane. *)
Theorem aer_contact_vertical_signed :
  fresh sigma phi psi K Q k1 kappa C t0 0 l (l+b) ->
  old sigma phi psi K Q k1 kappa C t0 0 l (l+b).
Proof.
move=> estimate lp inside t large low flat w u v sw [h [d [mass id eqn]]] iv.
have [high [tensor [dh _]]] := geo.
have [high0 [tensor0 [dh0 _]]] := geo0.
have cp := aer_chart_compact_image chart ck ka.
have pb : patch `<=` S.
  move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (@ka _ kx)).1.
have transfer := @aer_inward_vertical_charge
  R n m S U k k1 tube kp kk V Xi D curved P geo b small height patch.
have tv x : tilt0 x = tilt (i x) by rewrite /aer_tube_tilt /aer_tilt !aer_tangent_planeE.
have wv x : wt0 x = wt (i x) by [].
have [et it] := transfer tilt tilt0 cp pb
  (aer_tube_tilt_nonnegative tube) (@aer_tube_tilt_continuous R n m S U k tube)
  (aer_tube_tilt_nonnegative B0) (@aer_tube_tilt_continuous R n m S O k1 B0)
  tv.
have [ew iw] := transfer wt wt0 cp pb
  (@aer_tube_weight_nonnegative R n m S U Xi D curved)
  (@aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh)
  (@aer_tube_weight_nonnegative R n m S O Xi D curved)
  (@aer_tube_weight_continuous R n m S O k1 B0 Xi D curved high0 tensor0 dh0)
  wv.
have cc := aer_chart_compact_image chart (@euclidean_closed_metric_ball_compact R m 0 (4* l))
  (subset_trans inside ka).
have borel := closed_borel_set (compact_closed (@metric_hausdorff R X) cc).
have sub : psi @` cell `<=` patch by move=> _ [x cx <-]; exists x=> //; exact (inside _ cx).
have [probe _] := aer_inward_signed_compact lp sw.
have bw := aer_chart_lift_borel chart ck ka (continuous_borel_function probe.1).
have off x (out : ~ patch x) : back w x = 0 := aer_chart_lift_off _ _ out.
have bound x : `|back w x| <= 1.
  case: (pselect (patch x))=> px.
  - have /andP[lo hi] := aer_inward_signed_range sw (phi x).
    by rewrite (aer_chart_lift_on _ _ px) ger0_norm.
  by rewrite (off x px) normr0 ler01.
apply: (estimate lp inside t large _ flat w u v sw _ (iw _ _ bw bound off iv)).
- by rewrite (et _ borel sub) (ew _ borel sub).
exists h,d; split=> //.
- by rewrite same.
exact (it _ _ bw bound off id).
Qed.

Variable j : nat.
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).

(** Source for [aer_contact_vertical_centre]: blueprint eq:ct:child-parameter.
    Apply Theorem 3.1 with the larger curvature constant. The
    tube radius is reduced, if necessary, before the theorem
    is applied. This extends [aer_inward_vertical_centre]
    to either choice of reference charge. *)
Theorem aer_contact_vertical_centre :
  @aer_contact_signed_centre R n m curved j Q k1 kappa C t0 ->
  @is_euclidean_submanifold R n m j S ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  norm_class GT GN A psi j -> cls A psi j k1 ->
  (exists M : Hom T E, has_norm_differential NT N A psi 0 M /\
    forall v, N (M v) = NT v) ->
  aer_inward_normal_gauge S A psi j k1 ->
  aer_chart_variation S V K phi psi Q sigma ->
  0 <= b ->
  old sigma phi psi K Q k1 kappa C t0 0 l (l+b).
Proof.
move=> centre surface ow oa convex image reg diff iso frame var bn.
have var0 : aer_chart_variation S V0 K phi psi Q sigma.
  by rewrite /aer_chart_variation same.
apply: aer_contact_vertical_signed.
apply: (centre S O W A K phi psi B0 Xi D V0 P sigma l b surface geo0
  chart ow oa convex image ck ka reg diff iso frame var0 bn).
by move=> x ox; rewrite same=> sx; exact (@height x (conj ox.1 sx)).
Qed.
End ContactVerticalSigned.
