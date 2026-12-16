(** Kolasiński, Lemma 9.15. The sheet varifolds and the original
    varifold lift their weights through the original tangent field. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric HilbertFormCompactness GrassmannSubspaces ModuleQuotient SubspaceCarrier
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureNullModification
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  MeasureApproximateTangentUP HausdorffMeasure HausdorffClosedCoverAgreement
  NonnegativeSum NonnegativeSumSupport BorelFunctionUP
  MeasureSum MeasureDensity MetricDensities MetricDensityNumericalBounds NormMetric RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic CountingMeasure.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds
  AllardRectifiableVarifolds AllardRectifiableStructure AllardRectifiableDensity
  AllardRectifiableSum AllardSetVarifold.
From MK2 Require Import DecaySheetTangent DecaySheetMultiplicityIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.

Section DecaySheetVarifoldLift.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm_real_norm IP).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation plane := (@approximate_tangent_plane R n k).
Variables (V : set GB -> \bar R) (J : countType) (F : J -> set X).
Local Notation mu := (varifold_weight V).
Local Notation sheet_weight j := (measure_restrict H (F j)).
Local Notation sheet j := (@set_varifold R n k (F j)).
Local Notation W := (fun A : set GB => nonnegative_sum setT (fun j => sheet j A)).
Local Notation sigma := (fun A : set X => nonnegative_sum setT (fun j => sheet_weight j A)).
Local Notation lift t := (fun x : X => (x,t x):GB).

Lemma mk2_9_15_sheet_count_dominated_almost_everywhere (G : set X) :
  is_rectifiable_varifold V -> (forall j, F j `<=` G) ->
  (forall z, G z -> exists v,
    partial_function_graph (@metric_density R (real_norm_metric_space N) k mu) z v /\
    (@counting_measure R J [set j | F j z] <= v)%E) ->
  measure_almost_everywhere H [set z | exists v,
    partial_function_graph (@metric_density R (real_norm_metric_space N) k mu) z v /\
    (@counting_measure R J [set j | F j z] <= v)%E].
Proof.
move=> rect_V contains ordered.
have measure_H := @hausdorff_measure_is_measure R X k.
have [c [A [positive rect _ mu_eq [measure_sum radon_sum]]]] := rectifiable_weight_representation rect_V.
have finite K (compact_K : compact K) := radon_compact_finite radon_sum compact_K.
have density := @rectifiable_sum_density_ae R n k c A positive rect finite.
have ae := (measure_almost_everywhere_on_whole _ _).1 density.
apply: (@measure_almost_everywhere_mono R X H measure_H _ _ _ ae)=> z value.
case: (pselect (G z))=> Gz; first exact: ordered z Gz.
have empty : [set j | F j z] = set0.
  by apply/seteqP; split=> j //; move=> Fj; exfalso; exact: Gz (contains j z Fj).
exists (rectifiable_sum_density c A z); split; first by rewrite mu_eq.
rewrite empty (measure_empty (counting_measure_is_measure R J)).
have nonnegative := (@metric_densities_nonnegative R (real_norm_metric_space N) k _ z measure_sum).2.
by rewrite value.1 in nonnegative.
Qed.

Lemma mk2_9_15_sheet_common_lift :
  (k <= n)%N -> is_rectifiable_varifold V -> (forall j, @is_locally_rectifiable_set R n k (F j)) ->
  (forall j A, (sheet_weight j A <= mu A)%E) ->
  exists t : X -> GA, is_borel_function t /\
    V = measure_pushforward (lift t) mu /\
    forall j A, sheet j A = sheet_weight j ((lift t) @^-1` A).
Proof.
move=> dim rect_V rect_sheet dominates.
have measure_H := @hausdorff_measure_is_measure R X k.
have measure_V := varifold_measure rect_V.1.
have measure_mu := measure_pushforward_is_measure (@grassmann_bundle_point R n k) measure_V.
have [t [borel_t t_agrees V_eq]] := @allard_3_5_1_b_pushforward R n k V dim rect_V.
have point_on_mu : measure_almost_everywhere mu [set z | partial_function_graph (plane mu) z (t z)].
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ t_agrees)=> z [S [plane_v same]].
  change (t z = S) in same.
  change (partial_function_graph (plane mu) z (t z)).
  by rewrite same.
have measure_sheet j := measure_restrict_is_measure measure_H (F j).
have point_on_sheet j : measure_almost_everywhere (sheet_weight j)
    [set z | partial_function_graph (plane (sheet_weight j)) z (t z)].
  have on_sheet : measure_almost_everywhere (sheet_weight j)
      [set z | partial_function_graph (plane mu) z (t z)].
    apply/eqP; rewrite eq_le (measure_nonnegative (measure_sheet j)) andbT.
    by apply: le_trans (dominates j _) _; rewrite point_on_mu.
  have own := @set_approximate_tangent_plane_ae R n k (F j) (rect_sheet j).
  have own_restricted : measure_almost_everywhere (sheet_weight j)
      [set z | exists S, partial_function_graph (plane (sheet_weight j)) z S].
    exact own.
  apply: (@measure_almost_everywhere_mono R X (sheet_weight j) (measure_sheet j) _ _ _
    (@measure_almost_everywhere_and R X (sheet_weight j) (measure_sheet j) _ _ on_sheet own_restricted)).
  move=> z [t_mu [S t_sheet]].
  have projector_range (T : GA) : (grassmann_val (projector_subspace R n k T) : set E) =
      [set v | exists w, (set_val T : Hom E E) w = v].
    apply/seteqP; split=> v.
    - exact: (projector_subspaceE T v).1.
    exact: (projector_subspaceE T v).2.
  have plane_mu : measure_approximate_tangent_cone N mu k z = grassmann_val (projector_subspace R n k (t z)).
    by rewrite projector_range; exact: t_mu.
  have plane_sheet : measure_approximate_tangent_cone N (sheet_weight j) k z = grassmann_val (projector_subspace R n k S).
    by rewrite projector_range; exact: t_sheet.
  have same := @mk2_9_15_sheet_tangent_agreement R E _ N k (sheet_weight j) mu z
    (projector_subspace R n k S) (projector_subspace R n k (t z))
    (measure_sheet j) measure_mu (dominates j) plane_sheet plane_mu.
  change (partial_function_graph (plane (sheet_weight j)) z (t z)).
  rewrite approximate_tangent_planeE -projector_range.
  exact: etrans same plane_mu.
have lift_sheet j A : sheet j A = sheet_weight j ((lift t) @^-1` A).
  rewrite /set_varifold /measure_restrict.
  apply: (measure_null_modification_value measure_H (point_on_sheet j))=> z no_loss.
  split.
  - move=> [Fz [S [Sv Az]]]; split; first exact Fz.
    have t_here : partial_function_graph (plane (sheet_weight j)) z (t z).
      case: (pselect (partial_function_graph (plane (sheet_weight j)) z (t z)))=> [there|missing].
      - exact there.
      exfalso; apply: no_loss; by split.
    change (A ((z,t z):GB)).
    by rewrite (partial_function_single_valued t_here Sv).
  - move=> [Fz Az]; split; first exact Fz.
    exists (t z); split; last exact Az.
    case: (pselect (partial_function_graph (plane (sheet_weight j)) z (t z)))=> [there|missing].
    - exact there.
    exfalso; apply: no_loss; by split.
by exists t; split=> //; split.
Qed.

Theorem mk2_9_15_sheet_series_common_lift :
  (k <= n)%N -> is_rectifiable_varifold V -> (forall j, @is_locally_rectifiable_set R n k (F j)) ->
  (forall j A, (sheet_weight j A <= mu A)%E) ->
  exists t : X -> GA, is_borel_function t /\
    V = measure_pushforward (lift t) mu /\ W = measure_pushforward (lift t) sigma.
Proof.
move=> dim rect_V rect_sheet dominates.
have [t [borel_t [V_eq lift_sheet]]] := mk2_9_15_sheet_common_lift dim rect_V rect_sheet dominates.
exists t; split=> //; split=> //.
apply: funext=> A; rewrite /measure_pushforward.
apply: nonnegative_sum_ext=> j _.
exact: lift_sheet.
Qed.

Theorem mk2_9_15_sheet_series_dominated :
  (k <= n)%N -> is_rectifiable_varifold V -> (forall j, @is_locally_rectifiable_set R n k (F j)) ->
  measure_almost_everywhere H [set z | exists v,
    partial_function_graph (@metric_density R (real_norm_metric_space N) k mu) z v /\
    (@counting_measure R J [set j | F j z] <= v)%E] ->
  forall A, (W A <= V A)%E.
Proof.
move=> dim rect_V rect_sheet multiplicity.
have [measure_V radon_V] := rect_V.1.
have measure_H := @hausdorff_measure_is_measure R X k.
have borel_H := @hausdorff_measure_borel_regular R X k.
have [measure_mu radon_mu] := allard_3_1 rect_V.1.
have measure_sigma : is_measure sigma.
  apply: (@measure_sum_is_measure R X J setT (fun j => sheet_weight j) sigma _ (fun B => erefl)).
  by move=> j _; exact: measure_restrict_is_measure measure_H (F j).
have weight_order_on_borel B : borel_set B -> (sigma B <= mu B)%E.
  move=> borel_B.
  have measured_B := borel_regular_borel_measurable measure_H borel_H borel_B.
  have order := @mk2_9_15_sheet_multiplicity_dominated R X H J F B
    (@metric_density R (real_norm_metric_space N) k mu) measure_H measured_B
    (fun j => (rect_sheet j).1) multiplicity.
  have restriction : sigma B = nonnegative_sum setT (fun j => H (B `&` F j)).
    by apply: nonnegative_sum_ext=> j _; rewrite /measure_restrict setIC.
  have density := @allard_3_5_1_b_weight R n k V rect_V.
  have value := congr1 (fun f : set X -> \bar R => f B) density.
  by rewrite restriction value; exact order.
have weight_order B : (sigma B <= mu B)%E.
  have [C [contains [borel_C same]]] := borel_regular_cover (radon_borel_regular measure_mu radon_mu) B.
  rewrite same.
  exact: le_trans (measure_mono measure_sigma contains) (weight_order_on_borel C borel_C).
have dominates j B : (sheet_weight j B <= mu B)%E.
  exact: le_trans (@nonnegative_sum_term R J setT (fun a => sheet_weight a B) j Logic.I) (weight_order B).
have [t [_ [V_eq W_eq]]] := mk2_9_15_sheet_series_common_lift dim rect_V rect_sheet dominates.
move=> A.
have at_W := congr1 (fun M : set GB -> \bar R => M A) W_eq.
have at_V := congr1 (fun M : set GB -> \bar R => M A) V_eq.
by rewrite at_W at_V /measure_pushforward; exact: weight_order.
Qed.

Theorem mk2_9_15_sheet_series_weight_agrees (A : set X) :
  is_rectifiable_varifold V -> (forall j, @is_locally_rectifiable_set R n k (F j)) ->
  measure_measurable H A -> measure_almost_everywhere (measure_restrict H A)
    [set z | partial_function_graph (@metric_density R (real_norm_metric_space N) k mu) z
      (@counting_measure R J [set j | F j z])] ->
  varifold_weight W A = mu A.
Proof.
move=> rect_V rect_sheet measured_A multiplicity.
have measure_H := @hausdorff_measure_is_measure R X k.
have series : varifold_weight W A = nonnegative_sum setT (fun j => H (A `&` F j)).
  rewrite /varifold_weight /measure_pushforward.
  apply: nonnegative_sum_ext=> j _.
  change (varifold_weight (sheet j) A = H (A `&` F j)).
  by rewrite (@set_varifold_weight R n k (F j) (rect_sheet j)) /measure_restrict setIC.
have density := @allard_3_5_1_b_weight R n k V rect_V.
have value := congr1 (fun f : set X -> \bar R => f A) density.
rewrite series value.
exact: (@mk2_9_15_sheet_multiplicity_agrees R X H J F A
  (@metric_density R (real_norm_metric_space N) k mu) measure_H measured_A
  (fun j => (rect_sheet j).1) multiplicity).
Qed.

End DecaySheetVarifoldLift.
