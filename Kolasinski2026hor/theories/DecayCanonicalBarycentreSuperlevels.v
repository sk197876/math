(** Kolasiński, Lemma 9.17, eq:dg:on-X. Apply the 9.3
    affine-sheet model and 9.4 average bound on the good base.
    Federer 2.9.11 and 3.1.6 identify the ordinary gradient
    with the approximate derivative on that base. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerMetric InnerNorm HilbertFormCompactness EuclideanRectangularAdjoint EuclideanHomOperator
  HausdorffMeasure LipschitzUP LipschitzBasic NormDifferentialUP NormDifferentialEnlarge
  NormDifferentialSubtraction ApproximateDifferentialUP OrdinaryDifferentialOnDensityDomain EuclideanApproximateContext
  MeasureDensityPoints DensityMeasurableSets MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  PartialFunctionUP CountingMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier ComparisonSheetAffine
  ComparisonMultiplePointTranslation ComparisonDerivativeIdentities ComparisonFibreTiltAlmostEverywhere
  DecayComparisonBarycentreSuperlevels DecayProjectedTiltRepresentative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCanonicalBarycentreSuperlevels.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := k.+1.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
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
Variables (f : X m -> MP) (g v : E m -> E l) (Dg Dv : E m -> H) (M : X m -> GA).
Local Notation shifted := (fun x => mk2_9_3_translate_multiple_point (-v x) (f x)).
Local Notation average := (fun x => menne_multiple_point_average (shifted x)).
Local Notation C := (@mk2_9_15_sheet_carrier R m l Q p q A f).
Local Notation plane := (@approximate_tangent_plane R n m (measure_restrict HK C)).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation tilt z S := (@euclidean_operator_norm R n n (project S-project (M (p z)))).
Local Notation K := (Num.sqrt (2*Q%:R:R)).
Variable tangent : X n -> GA.

Theorem mk2_9_17_canonical_barycentre_projected_superlevels :
  mk2_8_2_projections T p q -> (0 < Q)%N -> A `<=` W -> measure_measurable Leb A ->
  (forall j, D j `<=` A /\ measure_measurable Leb (D j)) ->
  (forall j, is_metric_lipschitz_bound setT (u j) (1/2)) ->
  (forall j x, D j x -> menne_qpoint_support (f x) (u j x)) ->
  (forall x y, A x ->
    @counting_measure R J [set j | D j x /\ u j x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall x, W x -> has_norm_differential (N m) (N l) W v x (Dv x)) ->
  (forall x, A x -> slope (Dv x) <= 1/2 /\
    (forall z, project (M x) z=z <-> range (j+hom_comp i (Dv x)) z)) ->
  (forall x, A x -> g x=menne_multiple_point_average (f x)) ->
  measure_almost_everywhere Leb [set x | has_norm_differential (N m) (N l) setT g x (Dg x)] ->
  is_metric_lipschitz_bound setT pmap 1 ->
  measure_almost_everywhere (measure_restrict HK C) [set z | partial_function_graph plane z (tangent z)] ->
  forall r, 0 < r ->
    Leb ((A `&` [set x | r < slope (Dg x-Dv x)]) `\`
      (pmap @` (C `&` [set z | r < K*tilt z (tangent z)])))=0%E.
Proof.
move=> frame Q0 A_W measured_A domains lips support counts smooth comparison agrees ordinary projection measured_tangent r r0.
have sheet_lips j0 : is_metric_lipschitz (D j0) (u j0).
  exists (1/2:R); split; first by rewrite divr_gt0 ?ltr0n.
  split; first exact: (lips j0).1.
  by move=> x y _ _; exact: (lips j0).2 x y Logic.I Logic.I.
have affine := @mk2_9_3_active_sheet_affine_model R k l Q J A W D u f v Dv A_W measured_A
  (fun j0 => conj (domains j0).2 (sheet_lips j0)) (fun x Ax y => counts x y Ax) smooth.
have density := (density_complement_zero_points_conclusions A (euclidean_approximate_context R m)).2.2.2.1 measured_A.
have merge := measure_almost_everywhere_and LM ordinary
  (measure_almost_everywhere_and LM
    ((measure_almost_everywhere_on_implication _ _ _).1 affine)
    ((measure_almost_everywhere_on_implication _ _ _).1 density)).
have model_data : measure_almost_everywhere_on Leb A [set x | exists b F,
    menne_approximate_affine_model A shifted x (menne_affine_multiple_point b F) /\
    shifted x=menne_affine_multiple_point b F 0 /\
    has_approximate_differential (N l) A average x (Dg x-Dv x)].
  apply/(measure_almost_everywhere_on_implication _ _ _).
  apply: (measure_almost_everywhere_mono LM _ merge)=> x [Dx [models full]] Ax.
  have [e [F [_ _ _ model at_zero]]] := models Ax.
  exists (fun h => u (e h) x-v x),(fun h => F h-Dv x); split; first exact model.
  split; first exact at_zero.
  have ordinary_v := @norm_differential_enlarge R (E m) (E l) (N m) (N l) W setT v x (Dv x)
    (fun _ _ => Logic.I) (smooth x (A_W x Ax)).
  have residual := @norm_differential_subtract R (E m) (E l) (N m) (N l) (GN m) (GN l)
    setT g v x (Dg x) (Dv x) Dx ordinary_v.
  apply: (@ordinary_differential_on_density_domain R k (E l) (N l) (GN l) A average
    (fun y => g y-v y) x (Dg x-Dv x) _ Ax (full Ax) residual).
  by move=> y Ay; rewrite /average /shifted mk2_9_4_average_of_translated_multiple_point // agrees.
have high := @mk2_9_3_projected_high_tilt R k l Q J T p q A W f D u v Dv M
  frame Q0 A_W measured_A domains lips support counts smooth comparison r r0.
have with_tangent := @mk2_9_17_projected_tilt_in_measurable_tangents R m n pmap C
  (A `&` [set x | exists b F,
    menne_approximate_affine_model A shifted x (menne_affine_multiple_point b F) /\
    r < fine (menne_affine_metric_slope b F (0:E m))])
  tangent (fun z => tilt z.1 z.2) r K projection measured_tangent.
have incl : Leb ((A `&` [set x | exists b F,
    menne_approximate_affine_model A shifted x (menne_affine_multiple_point b F) /\
    r < fine (menne_affine_metric_slope b F (0:E m))]) `\`
    (pmap @` (C `&` [set z | r < K*tilt z (tangent z)])))=0%E.
  apply: with_tangent.
  apply: (measure_null_subset LM _ high)=> x [Ax miss]; split=> //.
  move=> [z [Cz [_ data]] eq]; apply: miss.
  by exists z; [exact: (conj Cz data)|exact eq].
exact: (@mk2_9_17_good_base_barycentre_superlevels R m l n Q A C pmap shifted
  (fun x => Dg x-Dv x) (fun z => tilt z (tangent z)) r (ltn0Sn k) Q0 model_data incl).
Qed.

End DecayCanonicalBarycentreSuperlevels.
