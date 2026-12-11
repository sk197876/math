(** Federer (1969), 4.5.9 (12), p. 489. The height slice of a
    locally flat boundary is the negative boundary of the height slice.
    Compact scalar cutoffs reduce the identity to Federer 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothTestSpaces SmoothTestEvaluation CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation
  CurrentSupportGeometry CurrentBoundary CurrentBoundarySupport
  CurrentTestExteriorDerivative CurrentTestFormProduct CurrentContraction
  SmoothCompactSet CurrentScalarCutoffs AlternatingZero
  LipschitzUP FlatCurrentsUP FlatCurrentUnion
  CurrentLocallyFlatBoundary CurrentFlatLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  MapSliceBallForm MapSliceImage MapSliceSupport MapSliceDefinition
  MapSliceLimitExtension MapSliceSliceLaws MapSliceLocalFlat
  EuclideanLebesgueDimensions MeasureAlmostUP MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLocalHeightSliceBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R N))).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R 1))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f : X -> Y.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U f.
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) =>
  norm_full_domain_interior NY y).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation D d := (@current_test_space R h2 N U hU d).
Local Notation cv d := (@current_value R h2 N U hU d).
Local Notation tv d := (@current_test_value R h2 N U hU d).
Local Notation supp d := (@current_test_support R h2 N d U hU).
Local Notation hE d := (@current_smooth_space_laws R h2 N U hU d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation bd d := (@current_boundary R h2 N d U hU).
Local Notation dT d := (@current_test_exterior_derivative R h2 N d U hU).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation lflat d := (@is_locally_flat_current R h2 N d U hU).
Local Notation contract k d psi T :=
  (@current_contraction R h2 N k d U hU (inc k psi) T).
Local Notation quotient k T hT y r :=
  (@map_slice_ball_quotient R h2 N 1 k U hU f hLocal T hT y r).
Local Notation slice_at k T hT y Z :=
  (@is_map_slice_at R h2 N 1 k U hU f hLocal T hT y Z).
Local Notation local_at k T hT y Z :=
  (@is_map_slice_local_at R h2 N 1 k U hU f hLocal T hT y Z).
Local Notation local_slice k T hT y :=
  (@map_slice_local R h2 N 1 k U hU f hLocal T hT y).
Local Notation one0 := (@zero_form R X R^o 1).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).

(** Source for [subgraph_height_slice_test_agreement]: the quotient
    defining a slice in 4.3.1, p. 437, evaluates on a test through
    contraction by that test, as in 4.3.1, p. 435. Used for compact
    scalar cutoffs in the boundary argument of 4.5.9 (12), p. 489. *)
Lemma subgraph_height_slice_test_agreement k (P Q : C (k + 1))
    (hP : flat (k + 1) P) (hQ : flat (k + 1) Q)
    (y : Y) (Z W : C k) (V : set X) (psi : D k) :
  slice_at k P hP y Z -> slice_at k Q hQ y W ->
  (forall rho : D (k + 1), supp (k + 1) rho `<=` V ->
    cv (k + 1) P rho = cv (k + 1) Q rho) ->
  supp k psi `<=` V -> cv k Z psi = cv k W psi.
Proof.
move=> hZ hW hAgree hPsi.
have hContraction : contract k 1 psi P = contract k 1 psi Q.
  apply: (@current_values_extensional R h2 N 1 U hU) => omega.
  rewrite !current_contraction_evaluation.
  apply: hAgree; apply: subset_trans _ hPsi.
  exact: (@map_slice_product_test_support R h2 N 1 k U hU psi omega).
have hImage : @map_slice_image R h2 N 1 k U hU f hLocal P hP psi =
    @map_slice_image R h2 N 1 k U hU f hLocal Q hQ psi.
  rewrite /map_slice_image.
  exact: (@current_flat_lipschitz_pushforward_congruence R h2 N 1 1
    U Full hU hFull f (fun _ _ => I) hLocal _ _ _ _ hContraction).
have hQuotient r : cv k (quotient k P hP y r) psi =
    cv k (quotient k Q hQ y r) psi.
  by rewrite !map_slice_ball_quotient_value /map_slice_functional hImage.
apply: (map_slice_radial_limit_unique (hZ psi)) => e he.
have [d [hd hD]] := hW psi e he.
exists d; split=> // r hr hrd.
by rewrite hQuotient; apply: hD.
Qed.

(** Source for [subgraph_compact_height_slice_boundary_germ]:
    the boundary of a compact flat height slice is the negative
    slice of its boundary, by 4.3.1, p. 437. A second compact flat
    input suffices if it agrees with the boundary near the support
    of the test used in 4.5.9 (12), p. 489. *)
Lemma subgraph_compact_height_slice_boundary_germ j
    (P : C (j.+1 + 1)) (hP : flat (j.+1 + 1) P)
    (Q : C (j + 1)) (hQ : flat (j + 1) Q)
    (y : Y) (Z : C j.+1) (W : C j) (V : set X) (psi : D j) :
  slice_at j.+1 P hP y Z -> slice_at j Q hQ y W ->
  (forall rho : D (j + 1), supp (j + 1) rho `<=` V ->
    cv (j + 1) (bd (j + 1) P) rho = cv (j + 1) Q rho) ->
  supp j psi `<=` V -> cv j (bd j Z) psi = - cv j W psi.
Proof.
move=> hZ hW hAgree hPsi.
pose hBd := @flat_current_boundary R h2 N (j + 1) U hU P hP.
have hSlice := (@federer_4_3_1_slice_boundary R h2 N 1 U hU
  f hLocal j P hP hBd y Z hZ).1.
rewrite expr1 scaleN1r in hSlice.
have hAction := subgraph_height_slice_test_agreement hSlice hW hAgree hPsi.
by rewrite current_value_negate in hAction; rewrite -hAction opprK.
Qed.

(** Source for [subgraph_height_cutoff_action]: on a test supported
    where the cutoff is one, contraction by the cutoff does not
    change the action, by 4.1.7, p. 358, as in 4.3.1, p. 437. *)
Local Lemma subgraph_height_cutoff_action d (gamma : D 0%N) (V : set X)
    (T : C d) (psi : D d) :
  (forall x, V x -> tv 0%N gamma x = one0) -> supp d psi `<=` V ->
  cv d (contract 0%N d gamma T) psi = cv d T psi.
Proof.
move=> hOne hPsi.
by rewrite current_contraction_evaluation (map_slice_cutoff_test_fix hOne hPsi).
Qed.

(** Source for [subgraph_local_height_slice_boundary]: the scalar
    case of the boundary relation of 4.3.1, p. 437, for locally flat
    currents, applied in 4.5.9 (12), p. 489. Each test and its exterior
    derivative are contained in a single compact cutoff germ. *)
Theorem subgraph_local_height_slice_boundary j (T : C (j.+1 + 1))
    (hT : lflat (j.+1 + 1) T) (hBd : lflat (j + 1) (bd (j + 1) T))
    (y : Y) (Z : C j.+1) (W : C j) :
  local_at j.+1 T hT y Z -> local_at j (bd (j + 1) T) hBd y W ->
  bd j Z = - W.
Proof.
move=> hZ hW.
apply: (@current_values_extensional R h2 N j U hU) => psi.
have [K hK] := smooth_test_support_bound (hE j) psi.
have [gamma [V [_ [hKV [_ hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 N U hU K.
have hPsi : supp j psi `<=` V := subset_trans hK hKV.
have hDerivative d (rho : D d) : supp d rho `<=` V ->
    supp d.+1 (dT d rho) `<=` V.
  move=> hRho.
  exact: (subset_trans (@current_test_exterior_support_subset R h2 N d U hU rho)
    hRho).
have hAgree (rho : D (j + 1)) (hRho : supp (j + 1) rho `<=` V) :
    cv (j + 1) (bd (j + 1) (contract 0%N (j.+1 + 1) gamma T)) rho =
    cv (j + 1) (contract 0%N (j + 1) gamma (bd (j + 1) T)) rho.
  rewrite current_boundary_evaluation.
  rewrite (subgraph_height_cutoff_action _ hOne
    (hDerivative (j + 1)%N rho hRho)).
  by rewrite (subgraph_height_cutoff_action _ hOne hRho)
    current_boundary_evaluation.
have hGerm := subgraph_compact_height_slice_boundary_germ
  (hZ gamma) (hW gamma) hAgree hPsi.
rewrite current_value_negate current_boundary_evaluation.
rewrite current_boundary_evaluation in hGerm.
rewrite (subgraph_height_cutoff_action _ hOne (hDerivative j psi hPsi))
  (subgraph_height_cutoff_action _ hOne hPsi) in hGerm.
exact: hGerm.
Qed.

(** Source for [subgraph_local_height_slice_boundary_almost]: the
    almost-everywhere local existence in 4.3.1, p. 437, makes the
    local scalar boundary identity available for the canonical
    slices in 4.5.9 (12), p. 489. *)
Theorem subgraph_local_height_slice_boundary_almost j (T : C (j.+1 + 1))
    (hT : lflat (j.+1 + 1) T) :
  let hBd := @locally_flat_current_boundary R h2 N (j + 1) U hU T hT in
  measure_almost_everywhere Leb
    [set y | bd j (local_slice j.+1 T hT y) =
      - local_slice j (bd (j + 1) T) hBd y].
Proof.
move=> hBd.
have hZA := @federer_4_3_1_slice_locally_flat R h2 N 1 j.+1
  U hU f hLocal T hT.
have hWA := @federer_4_3_1_slice_locally_flat R h2 N 1 j
  U hU f hLocal (bd (j + 1) T) hBd.
have hLeb := euclidean_lebesgue_is_measure R 1.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hZA hWA)) => y [hZ hW].
exact: (subgraph_local_height_slice_boundary hZ.1 hW.1).
Qed.
End SubgraphLocalHeightSliceBoundary.
