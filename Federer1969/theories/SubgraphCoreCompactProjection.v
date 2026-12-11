(** Federer (1969), 4.5.9(5), p. 492. The original projection on
    a compact cut uses a plateau height test. Its derivative and
    original boundary-commutation law give the perimeter estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  NormCompactFunctionBound NormDifferentialLinear NormRegularityOperations
  NormRegularity InnerNorm
  HilbertFormCompactness RealMetricBackground ScalarNormExtendedEmbedding
  MetricClosedBalls AlternatingForms
  CurrentSpaces CurrentDomain CurrentSupportGeometry CurrentBoundary
  CurrentIntegrationCriterion CurrentProperSupport CurrentCompactMapProper
  CurrentMapDifferential CurrentEuclideanLinearSmooth
  CurrentPushforwardUP CurrentPushforwardSealed CurrentPushforwardBoundary
  CurrentSmoothPushforwardMassBound CurrentFiniteMassRepresentation
  CurrentMassSealed SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation
  SmoothFormPullbackUP SmoothFormPullbackSealed
  HomSpaceTopology EuclideanHomOperator CoareaPerturbationBound
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient NormalTopCutoff
  SubgraphCutoffTopTest SubgraphHeightEmbedPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCompactProjection.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation pImage := (@subgraph_height_projection_image R n).
Local Notation pSmooth := (@subgraph_height_projection_smooth R n).
Local Notation spt m := (@current_support R h2 N setT hU m).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation cvX m := (@current_value R h2 N setT hU m).
Local Notation cvB m := (@current_value R h2 n setT hV m).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation pull := (@SmoothFormPullback.operator R h2 N n n
  setT setT hU hV p pImage pSmooth).
Local Notation proper m T := (@is_current_proper_on_support R h2 N n m
  setT hU setT T p pImage).
Local Notation push m T hp := (@CurrentPushforward.value R h2 N n m
  setT setT hU hV T p pImage pSmooth hp).
Local Notation aMass m := (@CurrentMass.value R h2 N m setT hU).
Local Notation bMass m := (@CurrentMass.value R h2 n m setT hV).

(** Source for [subgraph_core_compact_height_plateau]: a cutoff of
    4.5.8, p. 481, is identically one in an open neighbourhood of
    the compact carrier used for the projection on p. 492. *)
Lemma subgraph_core_compact_height_plateau (K : smooth_compact_set hNX setT) :
  exists (i : nat) (W : set XT), open W /\
    smooth_compact_carrier K `<=` W /\
    forall x, W x -> @normal_top_slab_cutoff R n i.+1 x = 1.
Proof.
pose NA := fun t : R^o => `|t|.
pose hNA := @scalar_absolute_value_norm R.
have hClass := @norm_class_linear R X R^o NX NA hNX hNA setT
  Y 0%N hU (@normal_top_height_bounded R n).
have [M [hM hBound]] := @norm_class_zero_compact_bounded R X R^o NX NA
  hNX hNA setT (smooth_compact_carrier K) Y (smooth_compact_is_compact K)
  (smooth_compact_in_domain K) (norm_class_continuous hClass).
pose i := Num.bound M.
have hi : M < i%:R := archi_boundP (ltW hM).
pose W := [set x : XT | `|Y x| < (i.+1%:R : R)].
have hY : continuous (fun x : XT => (Y x : real_line_metric R)).
  have hl := @norm_bounded_linear_continuous R X R^o NX NA hNX hNA
    Y (@normal_top_height_bounded R n).
  by move=> x; exact: (continuous_comp (hl x)
    (@scalar_norm_real_identity_continuous R (Y x))).
have eW : W = (fun x : XT => (Y x : real_line_metric R)) @^-1`
    [set t : real_line_metric R | mdist (0 : real_line_metric R) t < i.+1%:R].
  apply: funext => x; apply: propext.
  change ((`|Y x| < i.+1%:R) <->
    mdist (0 : real_line_metric R) (Y x : real_line_metric R) < i.+1%:R).
  by rewrite real_line_metric_distanceE sub0r normrN.
exists i, W; split.
- rewrite eW.
  exact: ((@continuousP XT (real_line_metric R)
    (fun x : XT => (Y x : real_line_metric R))).1 hY _
    (@metric_open_ball_open R (real_line_metric R) 0 i.+1%:R)).
split.
- move=> x hx; apply: le_lt_trans (hBound x hx) _.
  apply: lt_le_trans hi _; by rewrite ler_nat leqnSn.
move=> x hx; rewrite /normal_top_slab_cutoff.
exact: (@normal_top_cutoff_inner R i.+1 (Y x) (ltn0Sn i) (ltW hx)).
Qed.

(** Source for [subgraph_core_compact_projection_proper]: a compact
    cut in Federer 4.5.9(5), p. 492, has the original support
    properness required for the smooth projection. *)
Lemma subgraph_core_compact_projection_proper m (T : C m) :
  compact (spt m T : set XT) -> proper m T.
Proof.
exact: (@current_compact_map_proper R h2 N n m setT setT hU
  T p pImage (norm_class_continuous (pSmooth 0%N))).
Qed.

(** Source for [subgraph_core_compact_projection_top_test]: on
    the compact carrier in Federer 4.5.9(5), p. 492, the action of
    the actual projection is evaluated by the top plateau test. *)
Lemma subgraph_core_compact_projection_top_test (T : C n)
    (hp : proper n T) (phi : DT) i (W : set XT) :
  open W -> spt n T `<=` W ->
  (forall x, W x -> @normal_top_slab_cutoff R n i.+1 x = 1) ->
  cvB n (push n T hp) phi = cvX n T (@subgraph_beta_top_test R h2 n phi i).
Proof.
move=> hW hTW hPlateau.
apply: (@CurrentPushforward.laws R h2 N n n setT setT hU hV
  T p pImage pSmooth hp).
exists W; split; first exact: hW.
split; first exact: hTW.
split; first by move=> x _.
move=> x hx.
have hDifferential := @current_euclidean_linear_differential R N n p setT hU
  x Logic.I.
have hPull := smooth_form_pullback_values
  (@SmoothFormPullback.laws R h2 N n n setT setT hU hV p pImage pSmooth)
  (x := x) (smooth_test_inclusion hE phi) Logic.I hDifferential.
rewrite (@subgraph_beta_top_test_values R h2 n phi i x).1 hPull.
have hBeta := hPlateau x hx.
by rewrite /normal_top_slab_cutoff in hBeta; rewrite hBeta scale1r.
Qed.

(** Source for [subgraph_core_projection_mass_nonexpansive]: the
    actual projection decreases mass in every degree, as used for
    the projected boundary estimate in Federer 4.5.9(5), p. 492. *)
Lemma subgraph_core_projection_mass_nonexpansive m (T : C m)
    (hp : proper m T) : (bMass m (push m T hp) <= aMass m T)%E.
Proof.
case: (ltP (aMass m T) (+oo%E)) => hM.
- have hT := @current_finite_mass_representation R h2 N m setT hU T hM.
  have hNorm x : spt m T x ->
      @euclidean_operator_norm R N n (@current_map_differential R N n setT p x)
        <= 1.
    move=> _; rewrite subgraph_height_projection_differential.
    apply: hom_operator_norm_least; first exact: ler01.
    by move=> z; rewrite mul1r; exact: (@coarea_block_projection_norms R n 1
      z).1.
  have h := @current_smooth_pushforward_mass_bound_on_support R h2
    N n m setT setT hU hV T p pImage pSmooth hp hT 1 ler01 hNorm.
  by rewrite expr1n mul1e in h.
have -> : aMass m T = +oo%E by apply/eqP; rewrite eq_le leey hM.
exact: leey.
Qed.

(** Source for [subgraph_core_projection_boundary_mass_nonexpansive]:
    the projected perimeter is bounded by the mass of the original
    cut boundary in Federer 4.5.9(5), p. 492, by 4.1.7, p. 359. *)
Lemma subgraph_core_projection_boundary_mass_nonexpansive d (T : C d.+1)
    (hp : proper d.+1 T) :
  (bMass d (@current_boundary R h2 n d setT hV (push d.+1 T hp)) <=
    aMass d (@current_boundary R h2 N d setT hU T))%E.
Proof.
rewrite (@current_pushforward_boundary R h2 N n d setT setT hU hV
  T p pImage pSmooth hp).
exact: subgraph_core_projection_mass_nonexpansive.
Qed.

End SubgraphCoreCompactProjection.
