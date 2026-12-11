(** Federer (1969), 4.5.9, p. 482 (statement head) and 4.5.9(2), p. 487.
    The hypotheses of the head: f is an L^n measurable real valued
    function and T = E^n restricted f belongs to N^loc_n(R^n).  The
    equation T = E^n restricted f (4.1.7, p. 358) is expressed, as in
    the density formula of 4.5.8 ([federer_4_5_8_density]), by
      T(phi) = int <e_1 ^ ... ^ e_n, phi(x)> f(x) dL^n x
    for phi in D^n(R^n), the integral existing for every phi.  The
    endpoint of (2) holds without these hypotheses; they are kept to
    match the printed statement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom InnerNorm GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric CurrentDomain CurrentSpaces
  NormalCurrentsUP MeasureUP MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP PartialFunctionUP EuclideanLebesgueDimensions
  BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  NormalTopCoefficient SubgraphCurrentHead SubgraphCurrentBorel
  SubgraphCurrentMeanBorel SubgraphCurrentAlmost.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCurrentStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation action := (@current_value R h2 n setT hV n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).

(** Source for [subgraph_current_restriction]: "T = E^n restricted f",
    Federer 4.5.9, p. 482 (4.1.7, p. 358): T(phi) is the integral of
    <e_1 ^ ... ^ e_n, phi(x)> f(x) with respect to L^n, for every phi in
    D^n(R^n).  Definition (predicate). *)
Definition subgraph_current_restriction (T : CB) (f : R_n R n -> R) :=
  forall phi : DT, is_measure_integral Leb
    (real_total_integrand (fun y => coef phi y * f y)) (action T phi)%:E.

(** Source for [subgraph_current_hypotheses]: "If f is a real valued
    L^n measurable function such that T = E^n restricted f in
    N^loc_n(R^n)", Federer 4.5.9, p. 482.  Definition (the hypotheses
    of the theorem). *)
Definition subgraph_current_hypotheses (T : CB) (f : R_n R n -> R) :=
  [/\ is_measure_measurable_function Leb (real_total_integrand f),
    subgraph_current_restriction T f &
    @is_locally_normal_current R h2 n setT hV n T].

(** Source for [federer_4_5_9_2]: "(2) lambda, mu, F are Borel
    functions", Federer 4.5.9(2), p. 482, proved on p. 487.  F is the
    partial function (lambda + mu)/2: its domain is Borel and its
    inverse images of open sets are Borel.  Direct formalisation. *)
Theorem federer_4_5_9_2 (T : CB) (f : R_n R n -> R) :
  subgraph_current_hypotheses T f ->
  [/\ is_borel_function
        (subgraph_current_lower f : Z -> extended_real_line R),
    is_borel_function
        (subgraph_current_upper f : Z -> extended_real_line R),
    borel_set (partial_function_domain (subgraph_current_mean f)) &
    forall U : set (extended_real_line R), open U ->
      borel_set (partial_function_preimage (subgraph_current_mean f) U)].
Proof.
move=> _; have [hd hU] := subgraph_current_mean_borel f.
split=> //; [exact: subgraph_current_lower_borel|].
exact: subgraph_current_upper_borel.
Qed.

(** Source for [federer_4_5_9_almost_determined]: "lambda, mu, F, G,
    S, C, E are uniquely determined by T (because f is L^n almost
    determined by T)", Federer 4.5.9, p. 482: if f and g satisfy the
    hypotheses with the same T and agree L^n almost everywhere, then
    lambda, mu, F, G, C, E coincide.  Formalisation of the part not
    involving S, with the almost equality of f and g as hypothesis. *)
Theorem federer_4_5_9_almost_determined (T : CB) (f g : R_n R n -> R) :
  subgraph_current_hypotheses T f -> subgraph_current_hypotheses T g ->
  Leb (~` [set x | f x = g x]) = 0%E ->
  [/\ subgraph_current_lower f = subgraph_current_lower g,
    subgraph_current_upper f = subgraph_current_upper g,
    subgraph_current_mean f = subgraph_current_mean g,
    subgraph_current_region f = subgraph_current_region g &
    subgraph_current_core f = subgraph_current_core g /\
    subgraph_current_jump f = subgraph_current_jump g].
Proof. by move=> _ _; exact: subgraph_current_almost_determined. Qed.

End SubgraphCurrentStatement.
