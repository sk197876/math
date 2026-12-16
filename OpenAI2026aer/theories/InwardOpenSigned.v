(** OpenAI (2026), Lemma 8.1. The signed estimate in the restricted tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardOpenSigned.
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
Variables (S U W : set X) (k : R).
Local Notation base := (S `&` W).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation q := (@federer1959_nearest_point R n (closure base)).
Local Notation O := (U `&` (p @^-1` W)).
Local Notation Tan := (norm_tangent_cone N).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (ow : open W).
Local Notation surface := (aer_tube_manifold tube).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation L0 := (@metric_subset R GB (pt @^-1` O)).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation pos0 := (fun z : L0 => pt (set_val z)).
Local Notation B0 := (@aer_inward_open_tube R n m S U W k tube ow).
Local Notation oo := (@aer_inward_open_domain R n m S U W k tube ow).
Local Notation nearest := (@aer_inward_open_nearest R n m S U W k tube).
Variable V : set L -> \bar R.
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Local Notation nu := (measure_pushforward p mu).
Local Notation nu0 := (measure_pushforward q mu0).
Local Notation carrier := (U `&` measure_support mu).
Local Notation carrier0 := (O `&` measure_support mu0).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.
Local Notation rule := (@aer_inward_open_projected R n m S U W k tube V Xi D curved P geo).
Local Notation geo0 := (@aer_inward_open_selection R n m S U W k tube ow V Xi D curved P geo).
Local Notation i := (@aer_inward_open_embed R n m S U W).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation F := (fun z : L => p (pos z)).
Local Notation F0 := (fun z : L0 => q (pos0 z)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation proj0 w := (measure_pushforward F0 (measure_with_density V0 (real_total_integrand w))).
Variables (A K : set Y) (phi : E -> T) (psi : T -> E).
Hypotheses (chart : is_norm_coordinate_system GN GT base W A phi psi 2%N)
  (ck : compact K) (ka : K `<=` A).
Local Notation patch := (psi @` K).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation tilt0 := (aer_tube_tilt B0).
Local Notation wt := (@aer_tube_weight R n m S U Xi D curved).
Local Notation wt0 := (@aer_tube_weight R n m base O Xi D curved).
Local Notation old := (@aer_inward_signed_estimate R m n S nu Ha (proj tilt) (proj wt)).
Local Notation fresh := (@aer_inward_signed_estimate R m n base nu0 Ha (proj0 tilt0) (proj0 wt0)).
Variables (sigma : set Y -> \bar R) (Q : nat) (varkappa kappa C t0 : R)
  (z : Y) (l gamma : R).
Local Notation cell := (metric_closed_ball z (4* l)).

(** Source for [aer_inward_open_signed]: blueprint eq:in:bulksigned
    and eq:sx:signed:conclusion. All the measures have the same
    values on the small patch in the two tubes. The tests vanish
    on the rest of the original base. *)
Theorem aer_inward_open_signed :
  fresh sigma phi psi K Q varkappa kappa C t0 z l gamma ->
  old sigma phi psi K Q varkappa kappa C t0 z l gamma.
Proof.
move=> estimate lp inside t large small flat w a b sw [c [d [mass id eqn]]] ib.
have [high [tensor [dh _]]] := geo.
have [high0 [tensor0 [dh0 _]]] := geo0.
have cp := aer_chart_compact_image chart ck ka.
have pb : patch `<=` base.
  move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (@ka _ kx)).1.
have vals := @aer_inward_open_embed_value R n m S U W k tube ow Xi D curved.
have transfer := @aer_inward_open_charge R n m S U W k tube ow V Xi D curved P geo patch.
have tv x : tilt0 x = tilt (i x) by have [_ h _] := vals x.
have wv x : wt0 x = wt (i x) by have [_ _ h] := vals x.
have [et it] := transfer tilt tilt0 cp pb
  (aer_tube_tilt_nonnegative tube) (@aer_tube_tilt_continuous R n m S U k tube)
  (aer_tube_tilt_nonnegative B0) (@aer_tube_tilt_continuous R n m base O k B0)
  tv.
have [ew iw] := transfer wt wt0 cp pb
  (@aer_tube_weight_nonnegative R n m S U Xi D curved)
  (@aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh)
  (@aer_tube_weight_nonnegative R n m base O Xi D curved)
  (@aer_tube_weight_continuous R n m base O k B0 Xi D curved high0 tensor0 dh0)
  wv.
have cc := aer_chart_compact_image chart (@euclidean_closed_metric_ball_compact R m z (4* l))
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
apply: (estimate lp inside t large _ flat w a b sw _ (iw _ _ bw bound off ib)).
- by rewrite (et _ borel sub) (ew _ borel sub).
exists c,d; split=> //.
- apply: (@aer_inward_open_mass R n m S U W k tube ow V Xi D curved P geo _ _ _ _ mass).
  by move=> x out; apply: off=> hit; exact (out (pb _ hit)).
exact (it _ _ bw bound off id).
Qed.
End InwardOpenSigned.
