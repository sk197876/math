(** Federer (1969), 4.5.15, p. 510, at p=1. Use the
    positive-level estimate for each sign, as in 4.5.9(31),
    pp. 504–505. The two gradient integrals have disjoint
    carriers, and the reciprocal Sobolev power is subadditive. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom LinearGroupTopology TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormRegularityOperations NormClassOneUP NormClassOneLinearPostcompose LipschitzUP
  FiniteCoordinates EuclideanOneCoordinate EuclideanRectangularAdjoint LebesgueScalarMeasure
  EuclideanLebesgueDimensions EuclideanLebesgueRegularity EuclideanBallVolume EuclideanDistributionMeasureContext
  InnerOwnNormTopology HomeomorphismUP
  RealMetricBackground MeasurableFiniteRealParts CovariantMeasureOpenMeasurability
  BorelRegularMeasureUP TopologicalBorel
  MeasureUP MeasureBasic MeasureAlmostUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral MeasureIntegralComparison SummableSubsetRestriction
  SummableRealFunctionUP SummableRealArithmetic RadialHolderExtensionPolar
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension SmoothCompactSet
  RealTotalCharacteristicBounds TotalScalarCutoff
  RealPower RealPowerContinuity RealPowerDivision RealPowerExponentOrder
  SubgraphSmoothRegularLevels SubgraphSmoothSobolevData SubgraphPositiveSobolev.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_sobolev_reciprocal_power_add]: the
    passage from the two signs to the absolute value in the
    first-power isoperimetric estimate, Federer 4.5.9(31),
    pp. 504–505, and 4.5.15, p. 510. *)
Lemma subgraph_sobolev_reciprocal_power_add (R : realType) (r A B : R) :
  0<r -> r<=1 -> 0<=A -> 0<=B ->
  real_power (A+B) r <= real_power A r + real_power B r.
Proof.
move=> hr hr1 hA hB.
have hAB := addr_ge0 hA hB.
case: (eqVneq (A+B) 0)=> [e0|hNe].
  by rewrite e0 real_power_zero_base ?gt_eqF // addr_ge0 ?real_power_nonnegative.
have hAB0 : 0 < A+B by rewrite lt_neqAle eq_sym hNe hAB.
have hP : 0 < real_power (A+B) r := real_power_strictly_positive _ hAB0.
have hPart z : 0 <= z -> z <= A+B -> z/(A+B) <= real_power z r / real_power (A+B) r.
  move=> hz hZ; rewrite -real_power_division //.
  have hz0 : 0 <= z/(A+B) := divr_ge0 hz (ltW hAB0).
  have hz1 : z/(A+B) <= 1 by rewrite ler_pdivrMr // mul1r.
  have h := @real_power_exponent_order_below_one R (z/(A+B)) r 1 hz0 hz1 hr hr1.
  by rewrite real_power_one_exponent in h.
have hA' : A <= A+B by rewrite lerDl.
have hB' : B <= A+B by rewrite lerDr.
have hp := lerD (hPart _ hA hA') (hPart _ hB hB').
rewrite -!mulrDl mulfV ?gt_eqF // (ler_pdivlMr _ _ hP) mul1r in hp.
exact hp.
Qed.

Section SubgraphSmoothLone.
Variable R : realType.
Variable k : nat.
Local Notation n := (k.+2).
Local Notation X j := (R_n R j).
Local Notation h j := (@euclidean_inner_productP R j).
Local Notation N j := (inner_norm (h j)).
Local Notation hN j := (inner_norm_real_norm (h j)).
Local Notation XT j := (real_norm_metric_space (hN j)).
Local Notation IT j := (inner_metric_space (h j)).
Local Notation Full := (@setT (X n)).
Local Notation d := (n%:R:R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation s := (@euclidean_one_project R).
Local Notation b := (d/(d-1)).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation c := ((d * real_power alpha d^-1)^-1).
Local Notation Grad D x := (N n (euclidean_rectangular_adjoint (D x) (@coordinate_basis R 1 ord0))).
Local Notation Pos f := [set x : IT n | 0<s (f x)].
Local Notation u f x := (Num.max (s (f x)) 0).
Variable K : smooth_compact_set (hN n) Full.

Local Lemma subgraph_smooth_lone_positive (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)) G :
  norm_class (hN n) (hN 1) Full f n ->
  is_norm_class_one_field (N n) (N 1) Full f D ->
  (forall x, ~smooth_compact_carrier K x -> f x=0) ->
  is_measure_integral Leb (real_total_integrand (fun x => Grad D x)) G%:E ->
  exists I A : R, 0<=I /\ 0<=A /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power (u f x) b)) I%:E /\
    is_measure_subset_integral Leb (Pos f) (real_total_integrand (fun x => Grad D x)) A%:E /\
    real_power I b^-1 <= c*A.
Proof.
move=> hF hDf hOff hG.
have [hLip [hC [hGC hGoff]]] := @subgraph_smooth_sobolev_data R n f D hDf K hOff.
have hReg := @subgraph_smooth_regular_levels R n (ltn0Sn k.+1) f D hF hDf.
pose hIHB := @inner_own_norm_homeomorphism R (X n) _ (h n).
have hSC : continuous (fun x : XT n => (s (f x) : real_line_metric R)).
  move=> x.
  refine (@continuous_comp [the topologicalType of XT n] [the topologicalType of IT n]
    [the topologicalType of real_line_metric R] (fun y : XT n => (y : IT n))
    (fun y : IT n => (s (f y) : real_line_metric R)) x _ _).
  - exact: (@euclidean_distribution_norm_to_inner R n x).
  - exact: (@hC x).
have hUC : continuous (fun x : XT n => (u f x : real_line_metric R)).
  move=> x.
  refine (@continuous_comp [the topologicalType of XT n]
    [the topologicalType of real_line_metric R] [the topologicalType of real_line_metric R]
    (fun y : XT n => (s (f y) : real_line_metric R))
    (fun z : real_line_metric R => (Num.max z 0 : real_line_metric R)) x _ _).
  - exact: (@hSC x).
  - exact: (@finite_real_positive_part_continuous R (s (f x))).
have hd0 : 0<d by rewrite ltr0n.
have hd1 : 0<d-1 by rewrite subr_gt0; change ((1%:R:R)<n%:R); rewrite ltr_nat.
have hb : 0<b by rewrite divr_gt0.
have hU0 x : 0<=u f x by rewrite le_max lexx orbT.
have hPow := @real_power_continuous_comp R (XT n) (fun x => u f x) b hUC hU0 hb.
have hZero x : ~smooth_compact_carrier K x -> real_power (u f x) b = 0.
  move=> hx; by rewrite (hOff x hx) /euclidean_one_project ffunE maxxx real_power_zero_base ?gt_eqF.
have [I hI] := @subgraph_compact_scalar_integral R n K _ hPow hZero.
have hI0 : 0<=I by
  have h := @total_integral_nonnegative R (XT n) Leb _ I%:E hLeb
    (fun x => real_power_nonnegative (u f x) b) hI; rewrite lee_fin in h.
have hPos := @real_strict_upper_level_open R (IT n) _ 0 hC.
have hM := @borel_regular_open_measurable R _ Leb (@euclidean_lebesgue_borel_regular R n) _ hPos.
have [A hA] := @summable_measurable_zero_extension R (IT n) Leb hLeb (Pos f) _ hM (ex_intro _ G hG).
have hCut : is_measure_integral Leb (real_total_integrand (total_scalar_cutoff (Pos f) (fun x => Grad D x))) A%:E.
  apply: (measure_integral_graph_equivalent _ hA)=> x z.
  exact: (@total_scalar_cutoff_integrand_graph R (IT n) (Pos f) (fun x => Grad D x) x z).
have hA0 : 0<=A.
  have hNonnegative x : 0<= total_scalar_cutoff (Pos f) (fun x => Grad D x) x.
    case: (pselect (Pos f x))=> hx;
      by rewrite ?(@total_scalar_cutoff_on R _ _ _ _ hx) ?(@total_scalar_cutoff_off R _ _ _ _ hx)
        ?inner_norm_nonnegative.
  by have h := @total_integral_nonnegative R (IT n) Leb _ A%:E hLeb hNonnegative hCut; rewrite lee_fin in h.
have hK : @compact (IT n) (smooth_compact_carrier K).
  have h := continuous_compact (continuous_subspaceT (homeomorphism_inverse_continuous hIHB))
    (smooth_compact_is_compact K).
  by rewrite image_id in h.
exists I,A; repeat split=> //.
exact: (@subgraph_positive_sobolev_estimate R k f D hLip hC hDf (smooth_compact_carrier K)
  hK hOff hReg I A hI0 hA0 hI hA).
Qed.

(** Source for [federer_4_5_15_smooth_lone]: the endpoint
    p=1 of Federer 4.5.15, p. 510, with the coefficient from
    the characteristic-set estimate of 4.5.9(31), p. 505. *)
Theorem federer_4_5_15_smooth_lone (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)) G :
  norm_class (hN n) (hN 1) Full f n ->
  is_norm_class_one_field (N n) (N 1) Full f D ->
  (forall x, ~smooth_compact_carrier K x -> f x=0) ->
  is_measure_integral Leb (real_total_integrand (fun x => Grad D x)) G%:E ->
  exists I : R, 0<=I /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power `|s (f x)| b)) I%:E /\
    real_power I b^-1 <= c*G.
Proof.
move=> hF hDf hOff hG.
pose F x := -f x.
pose DF x := -D x.
have hF' : norm_class (hN n) (hN 1) Full F n.
  have h := @norm_class_scale R (X n) (X 1) (N n) (N 1) (hN n) (hN 1) Full f (-1) n hF.
  have e : (fun x => (-1:R) *: f x) = F by apply: funext=> x; rewrite scaleN1r.
  by rewrite -e.
pose M := (-1:R) *: @hom_identity R (X 1).
have hM : norm_bounded_linear (N 1) (N 1) M.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite /M hom_scaleE hom_identityE scaleN1r (real_seminorm_negate (hN 1).1) mul1r.
have hD := @norm_class_one_linear_postcompose R (X n) (X 1) (X 1) (N n) (N 1) (N 1)
  (hN n) (hN 1) Full f D M hDf hM.
have eF : (fun x => M (f x)) = F by apply: funext=> x; rewrite /M hom_scaleE hom_identityE scaleN1r.
have eDF : (fun x => hom_comp M (D x)) = DF.
  apply: funext=> x; apply: hom_ext=> v.
  by rewrite hom_compE /M /DF -[(-D x)]scaleN1r !hom_scaleE hom_identityE.
have hDf' : is_norm_class_one_field (N n) (N 1) Full F DF by rewrite -eF -eDF.
have hf0 x : ~smooth_compact_carrier K x -> F x=0 by move=> hx; rewrite /F (hOff x hx) oppr0.
have eS x : s (F x) = -s (f x) by rewrite /F /euclidean_one_project ffunE.
have eG x : Grad DF x = Grad D x.
  rewrite /DF -scaleN1r (linZ (@euclidean_rectangular_adjoint_linear R n 1)) hom_scaleE scaleN1r.
  by rewrite (real_seminorm_negate (hN n).1).
have hG' : is_measure_integral Leb (real_total_integrand (fun x => Grad DF x)) G%:E.
  apply: (measure_integral_graph_equivalent _ hG)=> x z.
  by rewrite !real_total_integrand_graph eG.
have [I [A [hI0 [hA0 [hI [hA hIA]]]]]] := @subgraph_smooth_lone_positive f D G hF hDf hOff hG.
have [J [B [hJ0 [hB0 [hJ [hB hJB]]]]]] := @subgraph_smooth_lone_positive F DF G hF' hDf' hf0 hG'.
have hd0 : 0<d by rewrite ltr0n.
have hd1 : 0<d-1 by rewrite subr_gt0; change ((1%:R:R)<n%:R); rewrite ltr_nat.
have hb : 0<b by rewrite divr_gt0.
have hb1 : 1<=b by rewrite ler_pdivlMr // mul1r lerBlDr lerDl ler01.
have hM0 : 0<=c by rewrite invr_ge0 mulr_ge0 ?real_power_nonnegative ?ltW.
have hPwr x : real_power `|s (f x)| b = real_power (u f x) b + real_power (u F x) b.
  case: (pselect (s (f x) <= 0))=> hx.
  - have hnx : 0<= -s (f x) by rewrite oppr_ge0.
    have eU : u f x = 0 := max_r hx.
    have eN : u F x = -s (f x) by rewrite eS (max_l hnx).
    rewrite eU eN real_power_zero_base ?gt_eqF // add0r.
    by rewrite -normrN (ger0_norm hnx).
  - have hgt : 0<s (f x) by rewrite ltNge; exact/negP.
    have hnx : -s (f x)<=0 by rewrite oppr_le0; exact: ltW hgt.
    have eU : u f x = s (f x) := max_l (ltW hgt).
    have eN : u F x = 0 by rewrite eS (max_r hnx).
    by rewrite eU eN real_power_zero_base ?gt_eqF // addr0 (gtr0_norm hgt).
have hInt := @real_total_integral_add R (IT n) Leb hLeb _ _ I J hI hJ.
have hInt' : is_measure_integral Leb (real_total_integrand (fun x => real_power `|s (f x)| b)) (I+J)%:E.
  apply: (measure_integral_graph_equivalent _ hInt)=> x z.
  by rewrite !real_total_integrand_graph hPwr.
pose gA := total_scalar_cutoff (Pos f) (fun x => Grad D x).
pose gB := total_scalar_cutoff (Pos F) (fun x => Grad D x).
have hAc : is_measure_integral Leb (real_total_integrand gA) A%:E.
  apply: (measure_integral_graph_equivalent _ hA)=> x z.
  exact: (@total_scalar_cutoff_integrand_graph R (IT n) (Pos f) _ x z).
have hBc : is_measure_integral Leb (real_total_integrand gB) B%:E.
  apply: (measure_integral_graph_equivalent _ hB)=> x z.
  rewrite /gB -(@total_scalar_cutoff_integrand_graph R (IT n) (Pos F) (fun x => Grad D x) x z).
  by rewrite !partial_function_zero_extension_graph !real_total_integrand_graph eG.
have hSum := @real_total_integral_add R (IT n) Leb hLeb gA gB A B hAc hBc.
have hDom x : gA x + gB x <= Grad D x.
  case: (pselect (Pos f x))=> hx; case: (pselect (Pos F x))=> hy.
  - change (is_true (0<s (f x))) in hx.
    change (is_true (0<s (F x))) in hy.
    by move: hy; rewrite eS oppr_gt0 ltNge (ltW hx).
  - by rewrite /gA /gB (@total_scalar_cutoff_on R (IT n) (Pos f) _ x hx)
      (@total_scalar_cutoff_off R (IT n) (Pos F) _ x hy) addr0.
  - by rewrite /gA /gB (@total_scalar_cutoff_off R (IT n) (Pos f) _ x hx)
      (@total_scalar_cutoff_on R (IT n) (Pos F) _ x hy) add0r.
  - by rewrite /gA /gB (@total_scalar_cutoff_off R (IT n) (Pos f) _ x hx)
      (@total_scalar_cutoff_off R (IT n) (Pos F) _ x hy) add0r inner_norm_nonnegative.
have hAB := @measure_integral_monotone R (IT n) Leb hLeb _ _ (A+B)%:E G%:E hSum hG
  (@real_total_pointwise_order_almost R (IT n) Leb hLeb _ _ hDom).
rewrite lee_fin in hAB.
exists (I+J); split; first exact: addr_ge0 hI0 hJ0.
split; first exact hInt'.
have hInv : 0 < b^-1 by rewrite invr_gt0.
have hInv1 : b^-1 <= 1 by rewrite -div1r ler_pdivrMr // mul1r.
have hSub := @subgraph_sobolev_reciprocal_power_add R b^-1 I J hInv hInv1 hI0 hJ0.
have hMon : c * (A+B) <= c*G := ler_wpM2l hM0 hAB.
have hCoeff : c*A+c*B <= c*G.
  by rewrite -mulrDr; exact: hMon.
exact: (le_trans hSub (le_trans (lerD hIA hJB) hCoeff)).
Qed.
End SubgraphSmoothLone.
