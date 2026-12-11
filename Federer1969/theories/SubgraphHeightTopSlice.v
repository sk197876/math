(** Federer (1969), 4.5.9(12), p. 489. The actual local 4.3.1 height
    slice of the signed top characteristic current has the Hausdorff
    action of the horizontal coordinate vector on its height fibre.
    Apply 4.3.8(2) to compact pieces and identify their local germs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerNorm
  InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanOneCoordinate EuclideanBlockLinearMaps
  ExteriorGrading FiniteExteriorPowers
  ExteriorMaps AlternatingForms AlternatingPairing AlternatingZero
  HausdorffMeasure EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality
  SummableRealFunctionUP MappingMultiplicity NormalTopSlab NormalTopSlabForm
  SubgraphCurrentHead
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation
  SmoothCompactExhaustionUP
  SmoothCompactExhaustionExistence CurrentSpaces CurrentSupportGeometry
  CurrentTestSupportValueZero CurrentContraction CurrentScalarCutoffs
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat
  MapSliceDefinition MapSliceLocalFlat SliceRectifiableTwoEndpoint
  SliceRectifiableTwoFibre SubgraphHeightSliceMap SubgraphHeightSliceGeometry
  SubgraphHeightSliceField SubgraphHeightSliceFieldValue SubgraphHeightTopLocal
  SubgraphLocalHeightSliceBoundary SubgraphHeightLevelPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightTopSlice.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation Line := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Hn := (@hausdorff_measure R IX n).
Local Notation hm := (@hausdorff_measure_is_measure R IX n).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation F := (@subgraph_height_map R n).
Local Notation hF := (@subgraph_height_map_local_lipschitz R n).
Local Notation Y := (@normal_top_height R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation horizontal := (exterior_power_map (hom_as_linear iota) n
  (e_lambda (@coordinate_basis R n) (ord_tuple n))).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation D m := (@current_test_space R h2 N setT hU m).
Local Notation tv m := (@current_test_value R h2 N setT hU m).
Local Notation cv m := (@current_value R h2 N setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 N setT hU m).
Local Notation tspt m := (@current_test_support R h2 N m setT hU).
Local Notation scalar := (@zero_form R X R^o).
Local Notation contract m b P := (@current_contraction R h2 N 0%N m setT hU
  (smooth_test_inclusion (hE 0%N) b) P).
Local Notation Index := (smooth_compact_set hNX setT).

Variable f : Z -> R.
Local Notation T := (@subgraph_signed_top R h2 n f).
Local Notation hT := (@subgraph_signed_top_locally_flat R h2 n f).
Local Notation A K := (@subgraph_height_top_compact_region R n f K).
Local Notation Q K := (@subgraph_signed_top_compact R h2 n f K).
Local Notation hA K := (@subgraph_height_top_compact_region_measurable R n f K).
Local Notation xi K := (@subgraph_height_top_field R n (A K)).
Local Notation hField K := (@subgraph_height_top_field_rectifiable R h2 n
  (A K) K (hA K) (fun _ hx => hx.2)).
Local Notation hSource K := (@subgraph_height_top_characteristic_source R h2 n
  (A K) (hA K)).
Local Notation hQ K := (@current_rectifiable_simple_density_flat R h2 N N
  setT hU K (xi K) (Q K) (hField K) (hSource K)).
Local Notation Qslice K y := (@map_slice R h2 N 1 n setT hU F hF
  (Q K) (hQ K) y).
Local Notation Tslice y := (@map_slice_local R h2 N 1 n setT hU F hF T hT y).

(** Source for [subgraph_height_top_slice_compact_action]: the
    compact version of the height slice calculation of Federer
    4.5.9(12), p. 489, by the action of 4.3.8(2), p. 444. *)
Local Lemma subgraph_height_top_slice_compact_action (K : Index) :
  measure_almost_everywhere Leb [set y : Line |
    @is_map_slice_at R h2 N 1 n setT hU F hF (Q K) (hQ K) y (Qslice K y) /\
    forall phi : D n, is_measure_integral Hn (real_total_integrand
      (fun x => pairing
        (if pselect (mapping_fibre F (A K) y x) then horizontal else 0)
        (tv n phi x))) (cv n (Qslice K y) phi)%:E].
Proof.
have hEx := @map_slice_exists_almost R h2 N 1 n setT hU F hF (Q K) (hQ K).
have hAct := @federer_4_3_8_2 R h2 N 1 n setT hU K
  (xi K) (hField K) (Q K) (hSource K) F hF.
have hOrient := @subgraph_height_top_fibre_field_almost R h2 n
  (A K) K (hField K).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hEx
    (measure_almost_everywhere_and hLeb hAct hOrient))) => y [hy [ha he]].
split; first exact: hy.
move=> phi.
apply: (measure_integral_almost_equal hm (ha phi)).
apply: (measure_almost_everywhere_mono hm _ he)=> x hx.
exists (pairing
  (if pselect (mapping_fibre F (A K) y x) then horizontal else 0)
  (tv n phi x))%:E.
split; last exact/real_total_integrand_graph.
apply/real_total_integrand_graph; by rewrite hx.
Qed.

(** Source for [subgraph_height_top_fibre_test_agreement]: the
    horizontal form evaluated on a fibre agrees with that for the
    compact truncation if the ambient test is supported in the
    compact piece used in Federer 4.5.9(12), p. 489. *)
Local Lemma subgraph_height_top_fibre_test_agreement
    (K : Index) (y : Line) (phi : D n) :
  tspt n phi `<=` smooth_compact_carrier K ->
  (fun x => pairing
    (if pselect (mapping_fibre F (A K) y x) then horizontal else 0)
    (tv n phi x)) =
  (fun x => pairing (@subgraph_height_fibre_field R n f (y ord0) x)
    (tv n phi x)).
Proof.
move=> hSupp; apply: funext=> x.
case: (pselect (smooth_compact_carrier K x))=> hx; last first.
  have e : tv n phi x = 0 :=
    @current_test_value_outside_support_bound R h2 N n setT hU phi
      (smooth_compact_carrier K) hSupp x hx.
  by rewrite e !(bil0r (@pairing_bilinear R X R^o n)).
have hHeight : F x = y <-> Y x = y ord0.
  split.
  - by move=> e; rewrite -subgraph_height_map_value e.
  - by move=> e; apply/ffunP=> i;
      rewrite (ord1 i) subgraph_height_map_value e.
have hEq : mapping_fibre F (A K) y x <->
    @subgraph_height_fibre R n f (y ord0) x.
  change ((@subgraph_current_region R n f x /\ smooth_compact_carrier K x) /\
      F x = y <-> @subgraph_current_region R n f x /\ Y x = y ord0).
  rewrite hHeight; split.
  - by move=> [[hg _] hs]; split.
  - by move=> [hg hs]; split; first by split.
rewrite /subgraph_height_fibre_field.
case: (pselect (mapping_fibre F (A K) y x))=> hAxy.
  by case: pselect=> // hN; case: hN; exact: hEq.1 hAxy.
have hn : ~ @subgraph_height_fibre R n f (y ord0) x.
  by move=> h; exact: hAxy (hEq.2 h).
by case: pselect.
Qed.

(** Source for [subgraph_signed_top_height_slice]: the local slice
    of the signed characteristic top current in Federer 4.5.9(12),
    p. 489, is the horizontal Hausdorff density on the height fibre.
    Compact pieces cover original test supports, and the 4.3.1 ball
    quotient depends only on the current near the test support. *)
Lemma subgraph_signed_top_height_slice :
  measure_almost_everywhere Leb [set y : Line |
    @is_current_rectifiable_source R h2 N n setT hU
      (@subgraph_height_fibre_field R n f (y ord0)) (Tslice y)].
Proof.
have [K hK] := @smooth_compact_exhaustion_exists R X NX hNX N
  (@coordinate_basis R N) (@coordinate_basisP R N) setT hU.
pose Good i := [set y |
  @is_map_slice_at R h2 N 1 n setT hU F hF
    (Q (K i)) (hQ (K i)) y (Qslice (K i) y) /\
  forall phi : D n, is_measure_integral Hn (real_total_integrand
    (fun x => pairing
      (if pselect (mapping_fibre F (A (K i)) y x) then horizontal else 0)
      (tv n phi x))) (cv n (Qslice (K i) y) phi)%:E].
have hAll : measure_almost_everywhere Leb (\bigcap_i Good i).
  apply: (measure_almost_everywhere_countable hLeb (countableP _))=> i _.
  exact: subgraph_height_top_slice_compact_action.
have hLocal := @federer_4_3_1_slice_locally_flat R h2 N 1 n
  setT hU F hF T hT.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAll hLocal)) => y [hy hLy] phi.
have [J hJ] := smooth_test_support_bound (hE n) phi.
have [i [V [_ [hJV hVK]]]] := smooth_compact_exhaustion_neighbourhood hK J.
have hSupp : tspt n phi `<=` smooth_compact_carrier (K i).
  exact: subset_trans hJ (subset_trans hJV hVK).
have [b [W [_ [hKW [_ hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 N setT hU (K i).
have hTest : forall rho : D N, tspt N rho `<=` smooth_compact_carrier (K i) ->
    cv N (contract N b T) rho = cv N (Q (K i)) rho.
  move=> rho hRho.
  rewrite current_contraction_evaluation
    (map_slice_cutoff_test_fix hOne (subset_trans hRho hKW)).
  exact: (@subgraph_signed_top_compact_agreement R h2 n f (K i) rho hRho).
have hValue := @subgraph_height_slice_test_agreement R h2 N setT hU
  F hF n (contract N b T) (Q (K i)) (hT b) (hQ (K i))
  y (contract n b (Tslice y)) (Qslice (K i) y)
  (smooth_compact_carrier (K i)) phi
  (hLy.1 b) (hy i I).1 hTest hSupp.
rewrite current_contraction_evaluation
  (map_slice_cutoff_test_fix hOne (subset_trans hSupp hKW)) in hValue.
have hInt := (hy i I).2 phi.
rewrite (@subgraph_height_top_fibre_test_agreement (K i) y phi hSupp)
  -hValue in hInt.
exact: hInt.
Qed.
End SubgraphHeightTopSlice.
