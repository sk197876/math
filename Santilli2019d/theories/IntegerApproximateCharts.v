(** Santilli (2019), Remark 2.10, pp. 1021–1022, with integer class.
    Density points of the agreement sets inherit the actual Taylor
    polynomials of the charts. Uniqueness identifies their values on
    overlaps, and the coordinate fields are measurable on the cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP MetricDensityZeroUnions
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormHigherSymmetricFormUP
  SymmetricMultiIndices PolynomialFunctions PolynomialTaylor.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ApproximateValueMeasurability
  ApproximatePolynomialUniqueness SmoothTaylorRecognition CoordinateTaylorJet ApproximateSmoothCharts SmoothChartCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegerApproximateCharts.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (inner_metric_space (IP l)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E F (N m) (N l) (hN m) (hN l)).
Local Notation HC f k := (norm_class_higher (N m) (N l) (fun i => ev i) (fun i => ZN i) setT f k).
Local Notation Poly := (PolynomialFunction E F).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation measurable mu f := (is_measure_measurable_function mu (partial_function_total f)).
Local Notation dz W x := (@santilli_2_3_density_zero R m W x).
Variables (A : set X) (f : X -> Y).
Local Notation candidate x k P := (@santilli_2_3_polynomial_candidate R m l A f x k 0 P).
Local Notation good k P x := (dz (~` A) x /\ candidate x k (P x)).

Theorem santilli_2_10_integer_charts (k : nat) (g : nat -> X -> Y) :
  (0 < m)%N -> (0 < l)%N -> measure_measurable L A -> measurable (measure_restrict L A) f ->
  (forall j, HC (g j) k.+1) -> L (A `\` (\bigcup_j [set x | g j x = f x])) = 0%E ->
  exists P : X -> Poly,
    measure_almost_everywhere_on L A [set x | good k.+1 P x] /\
    forall b, (symmetric_multi_degree b <= k.+1)%N -> measurable (measure_restrict L A)
      (fun x => (santilli_taylor_coordinate (P x) x b : Y)).
Proof.
move=> m0 l0 A_measured f_measured smooth covers.
pose C j : set X := A `&` [set x | f x = g j x].
have C_A j : C j `<=` A by move=> x [].
have C_g j : forall x, C j x -> f x = g j x by move=> x [].
have C_covers : L (A `\` (\bigcup_j C j)) = 0%E.
  apply: (measure_null_subset LM _ covers)=> x [Ax omitted]; split; first exact: Ax.
  move=> [j _ equal]; apply: omitted; exists j; first exact: I.
  exact: (conj Ax (esym equal)).
have C_measured j : measure_measurable L (C j).
  apply: santilli_2_10_agreement_set_measurable A_measured f_measured _.
  exact: (santilli_smooth_value_measurable (smooth j)).
have C_density j := santilli_2_11_measurable_density_points (C_measured j).
pose Good j := C j `&` [set x | dz (~` C j) x].
have bad_null : L (A `\` (\bigcup_j Good j)) = 0%E.
  have local_loss : L (\bigcup_j (C j `\` [set x | dz (~` C j) x])) = 0%E.
    exact: (@measure_null_countable_union R X nat L LM setT _ (countableP _) (fun j _ => C_density j)).
  apply: (measure_null_subset LM _ (measure_null_union LM C_covers local_loss)).
  move=> x [Ax no_chart]; case: (pselect ((\bigcup_j C j) x))=> [[j _ Cx]|no_cover].
  - right; exists j; first exact: I.
    split; first exact: Cx.
    by move=> dense; apply: no_chart; exists j; [exact: I|split].
  - by left; split.
have recognised j x : Good j x -> exists P,
    candidate x k.+1 P /\
    forall i, (i <= k.+1)%N -> is_norm_higher_differential_form (N m) (fun i => ev i) (fun i => ZN i)
      setT (g j) i x (polynomial_taylor_coefficient P i x).
  move=> [Cx dense].
  exact: (@santilli_2_10_recognise_integer_jet R m l A (C j) f (g j) x k m0 l0
    (smooth j) (C_A j) Cx (C_g j) dense).
have exists_P x : exists P : Poly, (\bigcup_j Good j) x -> dz (~` A) x /\ candidate x k.+1 P.
  case: (pselect ((\bigcup_j Good j) x))=> [[j _ Gx]|no_chart].
  - have [P [at_x actual]] := recognised j x Gx.
    exists P=> _; split; last exact: at_x.
    apply: (@metric_restricted_density_zero_subset R X m L _ _ x LM _ Gx.2).
    by move=> z outside Cz; exact: outside (C_A j z Cz).
  - by exists 0; move=> some; exfalso; exact: no_chart some.
have [P on_cover] := choice exists_P.
have almost_P : measure_almost_everywhere_on L A [set x | good k.+1 P x].
  apply: (measure_null_subset LM _ bad_null)=> x [Ax fails]; split; first exact: Ax.
  by move=> covered; exact: fails (on_cover x covered).
exists P; split; first exact: almost_P.
move=> b bk.
have fields j := santilli_2_10_smooth_coordinate_fields (smooth j).
have [field field_laws] := choice fields.
apply: (@santilli_2_10_measurable_from_countable_agreement R m l A _ C (fun j => field j b)
  C_measured C_A (fun j => (field_laws j).1 b bk) C_covers).
move=> j.
have exceptional_P : L (A `\` [set x | good k.+1 P x]) = 0%E := almost_P.
apply: (measure_null_subset LM _ (measure_null_union LM (C_density j) exceptional_P)).
move=> x [Cx no_agreement]; case: (pselect (dz (~` C j) x))=> [dense|not_dense]; last by left.
right; split; first exact: (C_A j x Cx).
move=> [density_A chosen]; apply: no_agreement.
have [Q [other actual]] := recognised j x (conj Cx dense).
have same := santilli_2_4_polynomial_unique_integer_order m0 density_A chosen other.
change (santilli_taylor_coordinate (P x) x b = field j b x).
rewrite same; symmetry; exact: ((field_laws j).2 b x Q bk (actual _ bk)).
Qed.

End IntegerApproximateCharts.
