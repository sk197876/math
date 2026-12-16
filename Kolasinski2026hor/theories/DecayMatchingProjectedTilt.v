(** Kolasiński, Lemma 9.22, equation (ip:tilt). Use the chosen
    sheets and translated affine approximation to put each scalar
    matching-gradient superlevel under a sheet tilt superlevel. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions FiniteCoordinates
  InnerMetric InnerNorm EuclideanRectangularAdjoint EuclideanHomOperator HausdorffMeasure LipschitzUP NormDifferentialUP
  ApproximateDifferentialUP MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction PartialFunctionUP CountingMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier ComparisonSheetAffine ComparisonMultiplePointTranslation
  ComparisonDerivativeIdentities ComparisonFibreTiltAlmostEverywhere DecayProjectedTiltRepresentative DecayMatchingDerivativeSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingProjectedTilt.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Local Notation GA := (projection_grassmann R n m).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation pmap := (fun z : X n => (p z : X m)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation project S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (A W : set (X m)) (D : J -> set (X m)) (u : J -> X m -> X l).
Variables (f : X m -> MP) (v : X m -> X l) (Dv : X m -> Hom (E m) (E l)).
Variables (Dh : X m -> Hom (E m) R^o) (M : X m -> GA) (tangent : X n -> GA).
Local Notation C := (@mk2_9_15_sheet_carrier R m l Q p q A f).
Local Notation plane := (@approximate_tangent_plane R n m (measure_restrict HK C)).
Local Notation shifted := (fun x : X m => mk2_9_3_translate_multiple_point (-v x) (f x)).
Local Notation h := (fun x : X m => menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation tilt z S := (@euclidean_operator_norm R n n (project S-project (M (p z)))).
Local Notation K := (Num.sqrt (2*Q%:R:R)).
Local Notation length x := (N m ([ffun e : 'I_m => Dh x (@coordinate_basis R m e)] : X m)).

Theorem mk2_9_22_matching_projected_superlevels :
  mk2_8_2_projections T p q -> (0 < Q)%N -> A `<=` W -> measure_measurable Leb A ->
  (forall j, D j `<=` A /\ measure_measurable Leb (D j)) ->
  (forall j, is_metric_lipschitz_bound setT (u j) (1/2)) ->
  (forall j x, D j x -> menne_qpoint_support (f x) (u j x)) ->
  (forall x y, A x ->
    @counting_measure R J [set j | D j x /\ u j x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall x, W x -> has_norm_differential (N m) (N l) W v x (Dv x)) ->
  (forall x, A x -> slope (Dv x) <= 1/2 /\
    (forall z, project (M x) z=z <-> range (j+hom_comp i (Dv x)) z)) ->
  measure_almost_everywhere_on Leb A [set x | has_approximate_differential (fun y : R^o => `|y|) A h x (Dh x)] ->
  is_metric_lipschitz_bound setT pmap 1 ->
  measure_almost_everywhere (measure_restrict HK C) [set z | partial_function_graph plane z (tangent z)] ->
  forall r, 0 < r ->
    Leb ((A `&` [set x | r < length x]) `\` (pmap @` (C `&` [set z | r < K*tilt z (tangent z)]))) = 0%E.
Proof.
move=> frame Q0 AW measured_A domains lips support counts smooth comparison derivative projection measured_tangent r r0.
have sheet_lips j0 : is_metric_lipschitz (D j0) (u j0).
  exists (1/2:R); split; first by rewrite divr_gt0 ?ltr0n.
  split; first exact: (lips j0).1.
  by move=> x y _ _; exact: (lips j0).2 x y Logic.I Logic.I.
have affine := @mk2_9_3_active_sheet_affine_model R k l Q J A W D u f v Dv AW measured_A
  (fun j0 => conj (domains j0).2 (sheet_lips j0)) (fun x Ax y => counts x y Ax) smooth.
have exact_height : (fun x : X m => menne_matching_distance (shifted x) (menne_repeated_point Q (0:X l))) = h.
  by apply: funext=> x; exact: esym (mk2_9_4_distance_to_comparison_height (v x) (f x)).
pose big_slope := (A `&` [set x | exists b F,
  menne_approximate_affine_model A shifted x (menne_affine_multiple_point b F) /\
  r < fine (menne_affine_metric_slope b F (0:E m))]).
pose witness := [set z : X n | C z /\ A (p z) /\ exists S,
  partial_function_graph plane z S /\ r < K*tilt z S].
have high : Leb (big_slope `\` (pmap @` witness))=0%E.
  exact: (@mk2_9_3_projected_high_tilt R k l Q J T p q A W f D u v Dv M
    frame Q0 AW measured_A domains lips support counts smooth comparison r r0).
have with_tangent := @mk2_9_17_projected_tilt_in_measurable_tangents R m n pmap C big_slope
  tangent (fun z => tilt z.1 z.2) r K projection measured_tangent.
pose target := (pmap @` (C `&` [set z | r < K*tilt z (tangent z)])).
have included : Leb (big_slope `\` target)=0%E.
  apply: with_tangent.
  apply: (@measure_null_subset R (X m) Leb LM _ (big_slope `\` (pmap @` witness)) _ high).
  move=> x [Ax miss]; split; first exact Ax.
  move=> [z [Cz [_ data]] eq]; apply: miss.
  by exists z; [exact: (conj Cz data)|exact eq].
pose P := [set x : X m | r < length x -> big_slope x].
have on_A : measure_almost_everywhere_on Leb A P.
  apply/(measure_almost_everywhere_on_implication Leb A).
  have ordinary := (measure_almost_everywhere_on_implication Leb A _).1 derivative.
  have sheets := (measure_almost_everywhere_on_implication Leb A _).1 affine.
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_and LM ordinary sheets)).
  move=> x [diff model] Ax bigger.
  have [e [F [_ _ _ models at_zero]]] := model Ax.
  split; first exact Ax.
  exists (fun j => u (e j) x-v x), (fun j => F j-Dv x); split; first exact models.
  have estimate := @mk2_9_22_matching_gradient_le_affine_slope R m l Q A shifted x _ _ (Dh x)
    (ltn0Sn k) Q0 models at_zero (ltac:(by rewrite exact_height; exact: diff Ax)).
  exact: lt_le_trans bigger estimate.
apply: (measure_null_subset LM _ (measure_null_union LM on_A included)).
move=> x [[Ax bigger] missed].
case: (pselect (P x))=> Px.
- right; exact: (conj (Px bigger) missed).
left; exact: (conj Ax Px).
Qed.

End DecayMatchingProjectedTilt.
