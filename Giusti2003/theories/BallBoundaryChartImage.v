(** Giusti (2003), section 8.5, pp. 284–285, and Theorem 10.3, p. 352.
    The spherical boundary chart preserves Lebesgue measure on the
    smaller chart strip by the area formula and its unit Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology InnerNormTopologyAdapters InnerNorm Hom HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormClassOneUP NormDifferentialLocalAgreement NormBoundedLinearTopology EuclideanCoordinateSplit
  EuclideanBallVolume FiniteCoordinates Bilinear
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue HausdorffMeasure
  LipschitzUP KirszbraunExtension KirszbraunExtensionUP LipschitzMeasurableImages
  EuclideanAreaFormula EuclideanLinearJacobian EuclideanJacobianMeasurable Jacobian JacobianUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureRestriction MeasurePushforward
  BorelRegularMeasureUP RegularMeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableGraphEquivalence PushforwardMeasurabilityTransfer RadonWeightedPushforwardIntegral
  MeasureIntegralUniqueness CharacteristicSubsetIntegral MeasureCharacteristicIntegral
  CharacteristicFunctionUP SummableRealFunctionUP PartitionMultiplicityIntegral.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryHalfBall.
From Giusti2003 Require Import BallBoundaryChartJacobian BallBoundaryChartLipschitz.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartImage.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation Haus := (@hausdorff_measure R E n.+1).
Local Notation hHaus := (@hausdorff_measure_is_measure R E n.+1).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation U := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation tail := (@coordinate_tail R n).
Local Notation head := (@coordinate_head R n).

Lemma giusti_8_5_smaller_strip_interior x : small x -> norm_domain_interior NX small x.
Proof.
have hTail (v : E) : `|(tail v : Z)| <= NX v.
  have he : @euclidean_join R n (tail v,head v) = v := @euclidean_splitK R n v.
  have e := @euclidean_join_norm R n (tail v) (head v).
  rewrite he inner_norm_topologyE in e.
  by rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 ?inner_norm_nonnegative // e lerDl sqr_ge0.
move=> hx; exists (r/2-`|(tail x : Z)|); split; first by rewrite subr_gt0.
move=> v hv; rewrite /giusti_8_5_ball_chart_smaller_strip /= (linD (@coordinate_tail_linear R n)).
apply: le_lt_trans (ler_normD _ _) _.
apply: le_lt_trans (lerD (lexx _) (hTail v)) _.
by move: hv; rewrite ltrBrDl.
Qed.

Lemma giusti_8_5_smaller_strip_measurable : measure_measurable Leb small.
Proof.
apply: (@borel_regular_open_measurable R _ Leb (@euclidean_lebesgue_borel_regular R n.+1)).
apply: (inner_norm_openP hX small).2.
rewrite openE=> x hx.
exact: (norm_domain_interior_neighbourhood hNX small x).1 (giusti_8_5_smaller_strip_interior hx).
Qed.

Theorem giusti_8_5_ball_chart_measurable_image (A : set E) :
  A `<=` small -> measure_measurable Leb A ->
  measure_measurable Leb (chart @` A) /\ Leb (chart @` A) = Leb A.
Proof.
move=> hAB hA.
have hBU x : small x -> U x.
  move=> hx.
  have hHalf : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
  move: hx; rewrite /giusti_8_5_ball_chart_smaller_strip /= inner_norm_topologyE=> hx.
  exact: lt_trans hx hHalf.
have hLip := @giusti_8_5_ball_chart_lipschitz R n r hr.
pose F := @euclidean_lipschitz_extension R n.+1 n.+1 small chart 3 hLip.
have hF := @euclidean_lipschitz_extension_specification R n.+1 n.+1 small chart 3 hLip.
have hGlobal : is_metric_lipschitz setT F.
  exists 3; split; first exact: ltr0n.
  exact: kirszbraun_extension_bound_law hF.
have [D hD] := (proj1 (@norm_class_firstP R X X NX NX hNX hNX U chart))
  (@giusti_8_5_ball_boundary_chart_regular R n r hr 1).
have hJ x : A x -> partial_function_graph (extended_euclidean_jacobian F) x 1%:E.
  move=> hx; have hxB := hAB x hx; have hxU := hBU x hxB.
  have hDer := @norm_class_one_differential R X X NX NX U chart D hD x hxU.
  have [d [hd hBall]] := giusti_8_5_smaller_strip_interior hxB.
  have hDF : has_norm_differential NX NX setT F x (D x).
    apply: (@norm_differential_local_agreement R X X NX NX hNX U setT chart F x (D x) d
      hd _ _ hDer).
    - move=> v hv; split; first by [].
      by move=> _; exact: hBU _ (hBall v hv).
    move=> v hv _; symmetry; exact: (kirszbraun_extension_agreement_law hF (hBall v hv)).
  exists (1:R); split=> //.
  apply/(euclidean_jacobian_graph n.+1 setT F x 1).
  exists (D x); split=> //.
  rewrite euclidean_linear_jacobian_determinant.
  exact: (@giusti_8_5_ball_chart_absolute_jacobian R n r x (D x) hDer).
have [a [hLeft hRight]] := @federer_3_2_3_1 R n.+1 n.+1 F A (leqnn _) hGlobal hA.
have hOne := @characteristic_subset_integral R E Leb A setT (fun _ => 1)
  hLeb hA (measure_measurable_whole hLeb).
have hConst : is_characteristic_function (setT : set E) (fun _ => (1:R)).
  split; first by move=> x _.
  by move=> x h; exact: (False_rect _ (h I)).
have hInt := hOne hConst; rewrite setIT in hInt.
have hLeft' : is_measure_subset_integral Leb A (real_total_integrand (fun _ => 1)) a.
  apply: (@measure_integral_graph_equivalent R E Leb _ _ a _ hLeft)=> x z.
  rewrite !partial_function_zero_extension_graph real_total_integrand_graph.
  case: (pselect (A x))=> hx.
  - split.
    + move=> [[_ hz]|[hNo hz]]; last by contradiction.
      left; split=> //; exact: (partial_function_single_valued (hJ x hx) hz).
    move=> [[_ <-]|[hNo hz]]; last by contradiction.
    left; split=> //; exact: hJ.
  split; move=> [[hAx _]|[hNo hz]]; try contradiction; by right.
have ea : a = Leb A := measure_integral_unique hLeft' hInt.
have hFChart x : A x -> F x = chart x.
  move=> hx; exact: (kirszbraun_extension_agreement_law hF (hAB _ hx)).
have hSet : F @` A = chart @` A.
  apply/seteqP; split=> y [x hx <-]; exists x=> //; by rewrite (hFChart x hx).
have hInj : {in A &, injective F}.
  move=> x y; rewrite !inE=> hx hy.
  rewrite (hFChart x hx) (hFChart y hy).
  exact: (can_inj (@giusti_8_5_ball_boundary_chart_involutive R n r)).
have hImage := @euclidean_lipschitz_measurable_image R n.+1 n.+1 F A hGlobal hA.
have eMeasure : Haus = Leb.
  apply: funext=> S; exact: (@euclidean_hausdorff_spherical_lebesgue R n.+1 S).1.
have hImageI := @injective_multiplicity_integral R E E F A Haus hHaus hInj hImage.
have eImage := measure_integral_unique hImageI hRight.
rewrite eMeasure hSet in hImage eImage.
by split=> //; rewrite eImage ea.
Qed.
Lemma giusti_8_5_smaller_strip_preserved x : small x -> small (chart x).
Proof. by rewrite /giusti_8_5_ball_chart_smaller_strip /= giusti_8_5_ball_boundary_chart_tail. Qed.

Theorem giusti_8_5_ball_chart_image_measure (A : set E) :
  A `<=` small -> Leb (chart @` A) = Leb A.
Proof.
have hRegular := borel_regular_is_regular hLeb (@euclidean_lebesgue_borel_regular R n.+1).
have hLe (C : set E) : C `<=` small -> (Leb (chart @` C) <= Leb C)%E.
  move=> hC; have [W [hCW [hW eW]]] := hRegular C.
  have hWS := measure_measurable_intersection hLeb hW giusti_8_5_smaller_strip_measurable.
  have hSub : C `<=` W `&` small by move=> x hx; split; [exact: hCW|exact: hC].
  have hImage : (chart @` C) `<=` (chart @` (W `&` small)).
    by move=> y [x hx <-]; exists x=> //; exact: hSub.
  have [_ eI] := @giusti_8_5_ball_chart_measurable_image (W `&` small) (fun x hx => hx.2) hWS.
  apply: le_trans (measure_mono hLeb hImage) _.
  rewrite eI eW.
  exact: (@measure_mono R E Leb hLeb (W `&` small) W (fun x hx => hx.1)).
move=> hA; apply/eqP; rewrite eq_le; apply/andP; split; first exact: hLe.
have hImage : (chart @` A) `<=` small.
  move=> y [x hx <-]; exact: giusti_8_5_smaller_strip_preserved (hA x hx).
have hTwice : chart @` (chart @` A) = A.
  apply/seteqP; split.
  - by move=> y [x [z hz <-] <-]; rewrite giusti_8_5_ball_boundary_chart_involutive.
  move=> y hy; exists (chart y); first by exists y.
  exact: giusti_8_5_ball_boundary_chart_involutive.
by move: (hLe _ hImage); rewrite hTwice.
Qed.

Theorem giusti_8_5_ball_chart_restricted_pushforward (A : set E) :
  A `<=` small -> measure_pushforward chart (measure_restrict Leb A) =
    measure_restrict Leb (chart @` A).
Proof.
move=> hA; apply: funext=> S.
rewrite /measure_pushforward /measure_restrict.
have hSub : A `&` (chart @^-1` S) `<=` small by move=> x hx; exact: hA x hx.1.
rewrite -(@giusti_8_5_ball_chart_image_measure _ hSub).
congr (Leb _).
apply/seteqP; split.
- by move=> y [x [hx hS] <-]; split; first by exists x.
by move=> y [[x hx <-] hS]; exists x.
Qed.
Theorem giusti_8_5_ball_chart_change_of_variables (A : set E) (g : E -> R) a :
  A `<=` small ->
  (is_measure_integral (measure_restrict Leb A)
    (real_total_integrand (fun x => g (chart x))) a <->
   is_measure_integral (measure_restrict Leb (chart @` A)) (real_total_integrand g) a).
Proof.
move=> hA.
pose mu := measure_restrict Leb A.
have hMu := measure_restrict_is_measure hLeb A.
have e := @giusti_8_5_ball_chart_restricted_pushforward A hA.
split.
- move=> h.
  have hIff := @real_total_pushforward_integral_iff R E E mu hMu chart g h.1 a.
  rewrite e in hIff; exact: hIff.1 h.
move=> h.
have hTarget : is_measure_measurable_function (measure_pushforward chart mu) (real_total_integrand g).
  rewrite e; exact: h.1.
have hGraph := @measurable_function_pushforward_precompose R E E (extended_real_line R)
  chart mu (real_total_integrand g) (can_inj (@giusti_8_5_ball_boundary_chart_involutive R n r)) hTarget.
have hComp : is_measure_measurable_function mu (real_total_integrand (fun x => g (chart x))).
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ hGraph)=> x z.
  change (partial_function_graph (real_total_integrand g) (chart x) z <->
    partial_function_graph (real_total_integrand (fun y => g (chart y))) x z).
  by rewrite !real_total_integrand_graph.
have hIff := @real_total_pushforward_integral_iff R E E mu hMu chart g hComp a.
rewrite e in hIff; exact: hIff.2 h.
Qed.
End BoundaryChartImage.
