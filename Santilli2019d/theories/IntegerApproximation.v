(** Santilli (2019), Theorem 2.12 for alpha = 0, p. 1022.
    Truncation and 2.11 give measurable jets through the original
    integer order. Isakov (1987), Theorem 1 gives the agreement on
    compact sets used in Kolasiński, Lemma 10.10. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP ContinuousMultilinearSealed ContinuousMultilinearUP NormClassHigherUP
  SymmetricMultiIndices.
From Isakov1987 Require Import FiniteJetExtension.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ApproximateTaylorTruncation
  ApproximateValueMeasurability CoordinateTaylorJet ApproximateLinearDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegerApproximation.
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
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation degree := (@symmetric_multi_degree m).
Local Notation zero := (symmetric_multi_zero m).

Theorem santilli_2_12_integer_approximation_on_compact (A : set X) (f : X -> Y) (k : nat) (epsilon : R) :
  (0 < m)%N -> (0 < l)%N ->
  measure_almost_everywhere_on L A [set x | @santilli_2_3_approximately_differentiable R m l A f x k.+1 0] ->
  (L A < +oo)%E -> 0 < epsilon ->
  exists (K : set X) (g : X -> Y),
    [ /\ compact K, K `<=` A, (L (A `\` K) < epsilon%:E)%E, HC g k.+1 & forall x, K x -> g x = f x ].
Proof.
move=> m0 l0 approximate finite_A epsilon0.
have lower : measure_almost_everywhere_on L A [set x | @santilli_2_3_approximately_differentiable R m l A f x k 1].
  apply: (measure_null_subset LM _ approximate)=> x [Ax bad]; split; first exact: Ax.
  by move=> at_x; exact: bad (santilli_2_12_approximate_differentiability_truncation at_x).
have [A_meas [P [h [at_P [coeffs _]]]]] := @santilli_2_11 R m l A f m0 l0 k lower.
have [_ f_meas] := santilli_2_11_value_measurable lower.
pose jet b x : Y := if b == zero then f x else santilli_taylor_coordinate (P x) x b.
have value x : A x -> jet zero x = f x by rewrite /jet eqxx.
have measurable_jet b : (degree b <= k.+1)%N ->
    is_measure_measurable_function (measure_restrict L A) (partial_function_total (jet b)).
  by move=> br; rewrite /jet; case: (b == zero); [exact: f_meas | exact: (coeffs b br)].
have ready : measure_almost_everywhere_on L A [set x |
    @santilli_2_3_polynomial_candidate R m l A f x k.+1 0 (P x) /\
    forall b, (degree b <= k.+1)%N -> jet b x = santilli_taylor_coordinate (P x) x b].
  apply: (measure_null_subset LM _ at_P)=> x [Ax fails]; split; first exact: Ax.
  move=> [_ chosen]; apply: fails.
  split; first exact: chosen.
  move=> b _; rewrite /jet; case: ifP=> [/eqP equal | _] //.
  subst b; by rewrite santilli_taylor_value_coordinate (chosen.2.1 Ax).
have isakov := @santilli_2_12_isakov_integer_jet R m l k.+1 A f P jet value measurable_jet ready.
have [K [g [compact_K included error smooth agrees]]] :=
  @isakov_1987_theorem_1_agreement R m l k.+1 A jet epsilon A_meas finite_A isakov epsilon0.
exists K, g; split=> // x Kx.
by rewrite agrees // (value x (included x Kx)).
Qed.

End IntegerApproximation.
