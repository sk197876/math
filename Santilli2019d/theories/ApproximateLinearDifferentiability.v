(** Santilli (2019), Theorem 2.11, pp. 1021–1022. The base case
    uses Federer's class-one approximation. In the successor case,
    truncate to apply the induction hypothesis, identify the resulting
    Taylor coefficients by uniqueness, and use Isakov and Federer
    to obtain the next class of charts. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostEquality PartialFunctionBasic MeasurableFunctionUP MeasurableAlmostModification
  ContinuousMultilinearSealed ContinuousMultilinearUP NormClassHigherUP
  SymmetricMultiIndices PolynomialFunctions.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ApproximateValueMeasurability
  ApproximatePolynomialUniqueness ApproximateTaylorTruncation CoordinateTaylorJet CountableSmoothAgreement
  ApproximateOrderOne IntegerApproximateCharts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateLinearDifferentiability.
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
Local Notation zero := (symmetric_multi_zero m).
Local Notation degree := (@symmetric_multi_degree m).
Variables (A : set X) (f : X -> Y).
Local Notation nu := (measure_restrict L A).
Local Notation measurable f := (is_measure_measurable_function nu (partial_function_total f)).
Local Notation candidate x k a P := (@santilli_2_3_polynomial_candidate R m l A f x k a P).
Local Notation approximate k a x := (@santilli_2_3_approximately_differentiable R m l A f x k a).
Local Notation dz W x := (@santilli_2_3_density_zero R m W x).
Local Notation coord P b := (fun x => (santilli_taylor_coordinate (P x) x b : Y)).

Theorem santilli_2_11 (m0 : (0 < m)%N) (l0 : (0 < l)%N) (k : nat) :
  measure_almost_everywhere_on L A [set x | approximate k 1 x] ->
  measure_measurable L A /\ exists (P : X -> Poly) (g : nat -> X -> Y),
    measure_almost_everywhere_on L A [set x | dz (~` A) x /\ candidate x k.+1 0 (P x)] /\
    (forall b, (degree b <= k.+1)%N -> measurable (coord P b)) /\
    (forall j, HC (g j) k.+1) /\ L (A `\` (\bigcup_j [set x | g j x = f x])) = 0%E.
Proof.
have of_charts i (g : nat -> X -> Y) : measure_measurable L A -> measurable f ->
    (forall j, HC (g j) i.+1) -> L (A `\` (\bigcup_j [set x | g j x = f x])) = 0%E ->
    measure_measurable L A /\ exists (P : X -> Poly) (h : nat -> X -> Y),
      measure_almost_everywhere_on L A [set x | dz (~` A) x /\ candidate x i.+1 0 (P x)] /\
      (forall b, (degree b <= i.+1)%N -> measurable (coord P b)) /\
      (forall j, HC (h j) i.+1) /\ L (A `\` (\bigcup_j [set x | h j x = f x])) = 0%E.
  move=> A_meas f_meas smooth cover.
  have [P [at_P coeffs]] := @santilli_2_10_integer_charts R m l A f i g m0 l0 A_meas f_meas smooth cover.
  split; first exact: A_meas.
  by exists P, g.
elim: k=> [|k induction] current.
- have [A_meas f_meas] := santilli_2_11_value_measurable current.
  have [g [smooth cover]] := santilli_2_11_order_zero_charts m0 current.
  exact: (of_charts _ g A_meas f_meas smooth cover).
have [A_meas f_meas] := santilli_2_11_value_measurable current.
have reduced : measure_almost_everywhere_on L A [set x | approximate k 1 x].
  apply: (measure_null_subset LM _ current)=> x [Ax bad]; split; first exact: Ax.
  move=> at_x; apply: bad.
  have [density [P p]] := at_x.2.2.2.
  have integer : approximate k.+1 0 x.
    split; first exact: m0.
    split; first exact: l0.
    split; first by rewrite lexx ler01.
    split; first exact: density.
    exists P; exact: santilli_2_11_integer_candidate_of_linear p.
  exact: santilli_2_12_approximate_differentiability_truncation integer.
have [_ [Q [h [at_Q [coeffs _]]]]] := induction reduced.
have select_poly x : exists P : Poly, approximate k.+1 1 x -> candidate x k.+1 1 P.
  case: (pselect (approximate k.+1 1 x))=> [at_x | no_poly].
  - have [P found] := at_x.2.2.2.2.
    by exists P.
  - by exists 0; move=> good; exfalso; exact: no_poly good.
have [P select_P] := choice select_poly.
pose jet b x : Y := if b == zero then f x else coord P b x.
have jet_value x : A x -> jet zero x = f x by rewrite /jet eqxx.
have jet_meas b : (degree b <= k.+1)%N -> measurable (jet b).
  move=> bound; rewrite /jet; case: (b == zero); first exact: f_meas.
  apply: (@measurable_function_almost_equal R X Y nu (measure_restrict_is_measure LM A)
    (partial_function_total (coord Q b)) _ (coeffs b bound)).
  apply: (measure_almost_equal_total _ _ _).2.
  change (L (A `\` [set x | coord Q b x = coord P b x]) = 0%E).
  apply: (measure_null_subset LM _ (measure_null_union LM at_Q current))=> x [Ax no_agreement].
  case: (pselect (approximate k.+1 1 x))=> [at_x|bad]; last by right; split.
  left; split; first exact: Ax.
  move=> [density_A q]; apply: no_agreement.
  change (santilli_taylor_coordinate (Q x) x b = santilli_taylor_coordinate (P x) x b).
  by rewrite (santilli_2_4_polynomial_unique_integer_order m0 density_A q
    (santilli_2_11_integer_candidate_of_linear (select_P x at_x))).
have jet_ready : measure_almost_everywhere_on L A [set x | candidate x k.+1 1 (P x) /\
    forall b, (degree b <= k.+1)%N -> jet b x = coord P b x].
  apply: (measure_null_subset LM _ current)=> x [Ax fails]; split; first exact: Ax.
  move=> at_x; apply: fails.
  have chosen := select_P x at_x.
  split; first exact: chosen.
  move=> b _; rewrite /jet; case: ifP=> [/eqP equal | _] //.
  subst b.
  by rewrite santilli_taylor_value_coordinate (chosen.2.1 Ax).
have isakov := @santilli_2_11_isakov_linear_jet R m l k.+1 A f P jet jet_value jet_meas jet_ready.
have [g [smooth cover]] := santilli_2_11_countable_smooth_agreement A_meas isakov.
have value_cover : L (A `\` (\bigcup_j [set x | g j x = f x])) = 0%E.
  by move: cover; rewrite /jet eqxx.
exact: (of_charts _ g A_meas f_meas smooth value_cover).
Qed.

End ApproximateLinearDifferentiability.
