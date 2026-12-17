(** Federer (1969), 4.3.5, pp. 441–443. Slicing by the ordered
    pair of maps agrees with slicing first by the first map and
    then by the second map, for almost every product parameter. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom LinearSubspaceRepresentationUP RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanLebesgueDimensions EuclideanBallVolume
  MetricClosedBalls LipschitzUP LipschitzConstant OpenLocalLipschitzCompact
  LipschitzNeighbourhoodRetractUP CurrentSpaces CurrentPointEvaluation CurrentDegreeTransport
  CurrentFlatNorm CurrentFlatDualSeminormBasic CurrentDomain FlatCurrentsUP
  FlatCurrentFinite FlatCurrentSpaces SmoothCompactSet CurrentLipschitzCompactImage
  FlatCurrentNeighbourhoodRetractSeparability MapSliceBallForm MapSliceImage
  MapSliceDefinition MapSliceTopAction MapSliceCurrent MapSliceTestDense ProductMeasure ProductNullSections ProductSections
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence
  MeasureBijectionUP MeasureBijectionLaws MeasureBijectionCoordinateTransport
  MeasureBijectionIntegralTransport MeasureBijectionTotalIntegral CartesianMeasureAlmost
  StackedNormalSliceParameters PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialZeroExtension MeasurableFunctionUP MeasurableGraphEquivalence
  SummableRealFunctionUP BaireRealAlgebra SlicePropertiesIntegral SlicePropertiesFlatEndpoint
  SlicePropertiesFlatSummable
  SlicePropertiesDegreeLocal SliceIteratedLinearContraction SliceIteratedLinearBallContraction
  SliceIteratedTopTests SliceIteratedHorizontalFubini SliceIteratedHorizontalTest
  SliceIteratedFibreTests SliceIteratedFibreDifferentiation SliceIteratedLimitAssembly.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIteratedProduct.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n v k : nat.
Local Notation X d := (R_n R d).
Local Notation Norm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation HN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (HN d)).
Local Notation E d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation Full d := (fun _ : X d => True).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (Norm d) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (Norm N) U x.
Variable K : smooth_compact_set (HN N) U.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R [the metricType R of M N]
  U (smooth_compact_carrier K).
Variables (f : X N -> X n) (g : X N -> X v) (h : X N -> X (n + v)).
Hypotheses (hf : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M n] U f)
  (hg : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M v] U g)
  (hh : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M (n + v)] U h).
Hypothesis hEq : forall x, U x -> h x = euclidean_block_join (f x, g x).
Local Notation m := (n + v)%N.
Local Notation join := (@euclidean_block_join R n v).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatK d := (@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d := (@current_flat_norm R h2 N d U hU K).
Local Notation FS d := (@flat_current_space R h2 N d U hU K).
Local Notation NF d := (@flat_current_norm R h2 N d U hU K).
Local Notation hNF d := (@flat_current_norm_is_norm R h2 N d U hU K).
Local Notation FT d := (real_norm_metric_space (hNF d)).
Local Notation inc d := (@flat_current_inclusion R h2 N d U hU K).
Local Notation test d := (@current_value R h2 N U hU d).
Local Notation Ctr d j s hs T hT :=
  (@map_slice_form_contraction R h2 N d j U hU s hs T hT).
Local Notation Slice d j s hs T hT :=
  (@map_slice R h2 N d j U hU s hs T hT).
Local Notation Quot d j s hs T hT :=
  (@map_slice_ball_quotient R h2 N d j U hU s hs T hT).
Local Notation tv d := (@current_test_value R h2 d (Full d) (hFull d) d).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation nu := (@euclidean_lebesgue_measure R v).
Local Notation xi := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation hn := (euclidean_lebesgue_is_measure R v).
Local Notation hx := (euclidean_lebesgue_is_measure R m).
Local Notation prod := (product_measure hm hn).
Local Notation hp := (product_measure_is_measure hm hn).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M v] y r).
Local Notation vol r := (euclidean_unit_ball_volume R v * r ^+ v).
Variable T : C (k + v + n).
Hypothesis hTK : FlatK (k + v + n) T.
Let hT : flat (k + v + n) T := ex_intro _ K hTK.
Let degree := @slice_iterated_degree n v k.
Let TH := @current_degree_transport R h2 N U hU _ _ degree T.
Let hTH := map_slice_flat_degree_transport degree hT.
Let hTHK : FlatK (k + m) TH := @slice_iterated_flatK_transport R h2 N U hU K _ _ degree T hTK.
Local Notation ActualP := (Slice n (k + v) f hf T hT).
Local Notation ActualH := (Slice m k h hh TH hTH).
Local Notation KG := (@current_lipschitz_compact_image R N v U (Full v)
  hU g (fun _ _ => Logic.I) hg K).

(** Source for [slice_iterated_joint_evaluation_support]: the
    evaluation of the joint slice vanishes off the image of the
    compact support, by 4.3.1, p. 437. In Federer 4.3.5, p. 442,
    the resulting second-coordinate density is supported in g(K). *)
Local Lemma slice_iterated_joint_evaluation_support y z :
  ~ (g @` smooth_compact_carrier K) z -> ActualH (join (y, z)) = 0.
Proof.
move=> hOff; apply: slice_degree_slice_off_image=> x hx0 he.
apply: hOff.
have hxK := @flat_current_supported_support R h2 N (k + m) U hU K TH hTHK x hx0.
exists x; first exact: hxK.
have hj := congr1 (@euclidean_block_split R n v) he.
rewrite (@hEq x (smooth_compact_in_domain K x hxK)) !euclidean_block_joinK in hj.
change (g x = z).
exact (congr1 (@snd (X n) (X v)) hj).
Qed.

(** Source for [slice_iterated_good_fibre]: existence and vanishing
    means of the section integrals in Federer 4.3.5, pp. 442–443. *)
Local Definition slice_iterated_good_fibre (z : X v) (u : X v -> FT k) : Prop :=
  let dist := real_total_integrand (fun t => NF k (u t - u z)) in
  (forall r, 0 < r -> exists J : R,
    is_measure_subset_integral nu (B z r) dist J%:E) /\
  (forall e, 0 < e -> exists d, 0 < d /\ forall r J, 0 < r -> r < d ->
    is_measure_subset_integral nu (B z r) dist J%:E -> J / vol r < e).

(** Source for [slice_iterated_second_limits]: the second factor
    differentiation of Federer 4.3.5, p. 443, with the original
    product-coordinate exchange of 2.6.5, pp. 119–120. *)
Local Lemma slice_iterated_second_limits (H0 : X m -> FT k) :
  is_measure_measurable_function xi (partial_function_total H0) ->
  is_measure_summable xi (real_total_integrand (fun w => NF k (H0 w))) ->
  measure_almost_everywhere prod [set yz |
    slice_iterated_good_fibre yz.2 (fun t => H0 (join (yz.1, t)))].
Proof.
move=> hH [a ha].
rewrite slice_real_total_integrandE in ha.
pose flip := @measure_bijection_swap R [the choiceType of E v] [the choiceType of E n] nu mu hn hm.
have hFlip := measure_bijection_compose flip
  (measure_bijection_inverse (euclidean_block_measure_bijection R n v)).
have hSwitch := measure_bijection_compose (euclidean_block_measure_bijection R v n) hFlip.
pose link (w : X (v + n)) : X m :=
  let zy := @euclidean_block_split R v n w in join (zy.2, zy.1).
pose H1 w := H0 (link w).
have hH1 : is_measure_measurable_function (@euclidean_lebesgue_measure R (v + n))
    (partial_function_total H1).
  have hMeasPull := (@measure_bijection_measurable_iff R _ _ _ _ _ _ hSwitch
    [the topologicalType of FT k] (partial_function_total H0)).2 hH.
  apply: (measurable_function_graph_equivalent _ hMeasPull)=> w c.
  exact: iff_refl.
have hNonneg w : (0 <= (NF k (H0 w))%:E)%E.
  by rewrite lee_fin; exact (real_seminorm_nonnegative (hNF k).1 (H0 w)).
have hA1 := measure_bijection_total_nonnegative_integral
  (euclidean_lebesgue_is_measure R (v + n)) hx hSwitch hNonneg ha.
have hSum1 : is_measure_summable (@euclidean_lebesgue_measure R (v + n))
    (real_total_integrand (fun w => NF k (H1 w))).
  by exists a; rewrite slice_real_total_integrandE.
have [D [hD hDense]] := @flat_current_neighbourhood_retract_separable R h2 N k U hU K hRet.
have hVD := @slice_iterated_metric_fibre_differentiation R v n (FS k) (NF k) (hNF k)
  H1 D hD hDense hH1 hSum1.
have hBack := (measure_bijection_almost_everywhere_iff
  (measure_bijection_swap hm hn) _).2 hVD.
apply: (measure_almost_everywhere_mono hp _ hBack)=> -[y z] hZ.
change (slice_iterated_good_fibre z (fun t => H1 (@euclidean_block_join R v n (t, y)))) in hZ.
change (slice_iterated_good_fibre z (fun t => H0 (join (y, t)))).
have hLink (p : (X v * X n)%type) : link (@euclidean_block_join R v n p) = join (p.2, p.1).
  by rewrite /link euclidean_block_joinK.
have hJoin : (fun t : X v => H1 (@euclidean_block_join R v n (t, y))) =
    (fun t : X v => H0 (join (y, t))).
  by apply: funext=> t; rewrite /H1 hLink.
by rewrite hJoin in hZ.
Qed.

(** Source for [federer_4_3_5]: the whole theorem of Federer 4.3.5,
    pp. 441–443, with the input degree displayed as (k+v)+n.
    The retract compact is the common F_K support. The signed
    smooth test identity identifies the first limit as a density
    on the second target, then 2.9.9 controls the last mean. *)
Theorem federer_4_3_5 :
  measure_almost_everywhere prod [set yz |
    exists hy : flat (k + v) (ActualP yz.1),
      Slice v k g hg (ActualP yz.1) hy yz.2 = ActualH (join yz)].
Proof.
have hFirst x : U x -> @euclidean_first_block R n v (h x) = f x.
  move=> hx0; change ((@euclidean_block_split R n v (h x)).1 = f x).
  by rewrite (@hEq x hx0) euclidean_block_joinK.
have hLast x : U x -> @euclidean_last_block R n v (h x) = g x.
  move=> hx0; change ((@euclidean_block_split R n v (h x)).2 = g x).
  by rewrite (@hEq x hx0) euclidean_block_joinK.
(* Federer 4.3.2(5), pp. 438–439, gives the two F_K representatives. *)
pose hfK := @norm_open_local_lipschitz_compact R (X N) (X n) (Norm N) (Norm n)
  (HN N) (HN n) U f (smooth_compact_carrier K) hU hf
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
pose hhK := @norm_open_local_lipschitz_compact R (X N) (X m) (Norm N) (Norm m)
  (HN N) (HN m) U h (smooth_compact_carrier K) hU hh
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have [P0 [hPValue _ _ hPLimit]] := @federer_4_3_2_5 R h2 N n (k + v) U hU K
  f hf (metric_lipschitz_constant hfK) (metric_lipschitz_constant_specification hfK) T hTK hT hRet.
have [H0 [hHValue hHM [a [ha _]] _]] := @federer_4_3_2_5 R h2 N m k U hU K
  h hh (metric_lipschitz_constant hhK) (metric_lipschitz_constant_specification hhK)
  TH hTHK hTH hRet.
pose P y := inc (k + v) (P0 y).
have hPK y : FlatK (k + v) (P y).
  exact: (subspace_representation_member (@flat_current_space_laws R h2 N (k + v) U hU K)).
pose hP y : flat (k + v) (P y) := ex_intro _ K (hPK y).
have hLp : measure_almost_everywhere mu [set y | forall e, 0 < e ->
    exists d, 0 < d /\ forall r, 0 < r -> r < d ->
    (FK (k + v) (P y - Quot n (k + v) f hf T hT y r) < e%:E)%E].
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_and hm hPValue hPLimit))=> y [hPy [hDist hSmall]] e he.
  have [d [hd hD]] := hSmall e he; exists d; split=> // r hr hrd.
  have [J [hJ hBound]] := hDist r hr.
  rewrite /P hPy; apply: le_lt_trans hBound _.
  by rewrite lte_fin; exact: hD r J hr hrd hJ.
have hHoriz psi theta := @slice_iterated_horizontal_test R h2 N n v k U hU K f g h
  hf hg hh hFirst hLast T hTK hT P hPK hLp psi theta.
have [Cs [hCs hCsDense]] := @map_slice_test_flat_dense R h2 N k U hU K.
have [Ct [hCt hCtDense]] := @map_slice_test_flat_dense R h2 v v (Full v) (hFull v) KG.
have hTests psi : measure_almost_everywhere mu [set y | forall theta, Ct theta ->
    is_measure_integral nu (real_total_integrand (fun z =>
      slice_iterated_top_form_coefficient (tv v theta z) * test k (ActualH (join (y, z))) psi))
      (test k (Ctr v k g hg (P y) (hP y) (tv v theta)) psi)%:E].
  exact: (measure_almost_everywhere_countable hm hCt (fun theta _ => hHoriz psi theta)).
have hOne : is_slice_bounded_baire_function (fun _ : X m => 1).
  split; first exact: baire_real_constant.
  by exists 1; split; [exact: ler01 | move=> w; rewrite normr1].
have hSummable psi : measure_almost_everywhere mu [set y | is_measure_summable nu
    (real_total_integrand (fun z => test k (ActualH (join (y, z))) psi))].
  have hI := @federer_4_3_2_1 R h2 N m k U hU h hh TH hTH (fun _ => 1) psi hOne.
  pose u w := test k (ActualH w) psi.
  have hE : (fun w => 1 * u w) = u by apply: funext=> w; rewrite mul1r.
  change (is_measure_integral xi (real_total_integrand (fun w => 1 * u w))
    (test k (Ctr m k h hh TH hTH (slice_scalar_volume_form h2 (fun _ => 1))) psi)%:E) in hI.
  rewrite hE in hI.
  have hSU : is_measure_summable xi (real_total_integrand u) by eexists; exact: hI.
  have [b [_ [hSec _]]] := slice_iterated_horizontal_fubini hSU.
  apply: (measure_almost_everywhere_mono hm _ hSec)=> y hy.
  by exists (b y).
(* Federer 2.6.2(3), pp. 115–117, transfers equality of the joint
   representative to almost every second section. *)
have hPairs := (measure_bijection_almost_everywhere_iff
  (measure_bijection_inverse (euclidean_block_measure_bijection R n v)) _).2 hHValue.
have hSections : measure_almost_everywhere mu [set y |
    measure_almost_everywhere nu [set z | inc k (H0 (join (y, z))) = ActualH (join (y, z))]].
  exact: (product_null_vertical_sections hPairs).
have hBall psi : measure_almost_everywhere mu [set y | forall z r,
    is_measure_subset_integral nu (B z r)
      (real_total_integrand (fun w => test k (inc k (H0 (join (y, w)))) psi))
      (test k (Ctr v k g hg (P y) (hP y) (map_slice_ball_form h2 z r)) psi)%:E].
  have hGood := measure_almost_everywhere_and hm hSections
    (measure_almost_everywhere_and hm (hSummable psi) (hTests psi)).
  apply: (measure_almost_everywhere_mono hm _ hGood)=> y [hy [hInt hTest]] z r.
  have hOff w : ~ (g @` smooth_compact_carrier K) w -> test k (ActualH (join (y, w))) psi = 0.
    move=> hw; rewrite (slice_iterated_joint_evaluation_support y hw).
    change (current_point_evaluation psi 0 = 0); exact: linear0.
  have hB := @slice_iterated_fibre_ball_from_tests R h2 N v k U hU K g hg
    (P y) (hPK y) (hP y) psi _ Ct hInt hOff hCtDense hTest z r.
  (* Federer 2.4.4(5), pp. 82–83, in both directions: replace the
     joint slice by its representative on the section. *)
  apply: (measure_integral_almost_equal hn hB).
  apply: (measure_almost_everywhere_mono hn _ hy)=> w hw.
  change (inc k (H0 (join (y, w))) = ActualH (join (y, w))) in hw.
  case: (pselect (B z r w))=> hW.
  - exists (test k (ActualH (join (y, w))) psi)%:E.
    rewrite !partial_function_zero_extension_graph.
    by split; left; split=> //; rewrite real_total_integrand_graph ?hw.
  - exists (0 : \bar R).
    by rewrite !partial_function_zero_extension_graph; split; right; split.
have hAll := measure_almost_everywhere_countable hm hCs (fun psi _ => hBall psi).
have hFirstGood := @product_almost_everywhere_first_factor R [the choiceType of E n]
  [the choiceType of E v] mu nu hm hn _
  (measure_almost_everywhere_and hm hPValue hAll).
have hSum0 : is_measure_summable xi (real_total_integrand (fun w => NF k (H0 w))).
  by exists a; rewrite slice_real_total_integrandE.
have hSecondGood := slice_iterated_second_limits hHM hSum0.
have hGood := measure_almost_everywhere_and hp hPairs
  (measure_almost_everywhere_and hp hFirstGood hSecondGood).
apply: (measure_almost_everywhere_mono hp _ hGood)=> -[y z] [hH0 [[hP0 hForms] [hJ hLim]]].
pose J r := xget 0 [set b : R | is_measure_subset_integral nu (B z r)
  (real_total_integrand (fun w => NF k (H0 (join (y, w)) - H0 (join (y, z))))) b%:E].
have hJ0 r : 0 < r -> is_measure_subset_integral nu (B z r)
    (real_total_integrand (fun w => NF k (H0 (join (y, w)) - H0 (join (y, z))))) (J r)%:E.
  by move=> hr; exact: (xgetPex 0 (hJ r hr)).
have hLim0 e : 0 < e -> exists d, 0 < d /\ forall r, 0 < r -> r < d -> J r / vol r < e.
  move=> he; have [d [hd hD]] := hLim e he.
  by exists d; split=> // r hr hrd; exact: hD r (J r) hr hrd (hJ0 r hr).
(* Federer 4.3.1, p. 437, identifies the second slice from the
   vanishing F_K error of its normalized contractions. *)
have hFinal := @slice_iterated_fibre_slice R h2 N v k U hU K g hg
  (P y) (hPK y) (hP y) z (fun w => H0 (join (y, w))) Cs hCsDense
  (fun psi hPsi r _ => hForms psi hPsi z r) J hJ0 hLim0.
move: (hP y) hFinal; rewrite /P hP0=> hPy hFinal.
exists hPy; exact: etrans hFinal hH0.
Qed.

End SliceIteratedProduct.
