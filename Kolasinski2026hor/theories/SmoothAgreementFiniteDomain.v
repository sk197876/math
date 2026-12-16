(** Kolasiński, Lemma 10.10 on a finite-measure domain. Choose
    the integer Taylor polynomial of each order. Isakov's compact
    sets carry those Whitney jets, whose common lower coefficients
    agree by truncation. Apply Whitney's infinite-order extension
    theorem to the intersection. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  PartialFunctionBasic MeasurableFunctionUP PolynomialFunctions PolynomialTaylor
  SymmetricMultiIndices GeometricErrorBudget NormRegularity WhitneyModulusUP.
From Isakov1987 Require Import ApproximateJet CompactApproximateJet PolynomialJet FiniteJetExtension.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ApproximateTaylorTruncation
  CoordinateTaylorJet ChosenIntegerJet.
From MK2 Require Import SmoothAgreementIntersection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothAgreementFiniteDomain.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R k).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (IP k)).
Local Notation Z := (inner_metric_space (IP l)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation Poly := (PolynomialFunction E Y).
Local Notation coef := (polynomial_taylor_coefficient (K:=R)).
Variables (A : set X) (f : X -> Z).
Local Notation approx r a := (@santilli_2_3_approximately_differentiable R k l A f a r 0).
Local Notation candidate r a Q := (@santilli_2_3_polynomial_candidate R k l A f a r 0 Q).

Theorem mk2_10_10_smooth_agreement_on_finite_domain (epsilon : R) :
  (0 < k)%N -> (0 < l)%N -> measure_measurable L A -> (L A < +oo)%E ->
  is_measure_measurable_function (measure_restrict L A) (partial_function_total f) ->
  (forall r a, (0 < r)%N -> A a -> approx r a) -> 0 < epsilon ->
  exists (C : set X) (g : E -> Y),
    [ /\ compact C, C `<=` A, (L (A `\` C) < epsilon%:E)%E,
      norm_class_all_orders (hN k) (hN l) setT g & forall a, C a -> g a = f a ].
Proof.
move=> k0 l0 A_measured finite_A f_measured approximate epsilon0.
have at_order r a : A a -> approx r a.
  case: r=> [|r] Aa; last exact: (approximate r.+1 a (ltn0Sn r) Aa).
  have [d0 [c0 [alpha [density [Q polynomial]]]]] := approximate 1%N a (ltn0Sn 0) Aa.
  have [P [at_P _]] := santilli_2_12_approximate_polynomial_truncation polynomial.
  split; first exact: d0.
  split; first exact: c0.
  split; first exact: alpha.
  split; first exact: density.
  exists P; exact: santilli_2_11_integer_candidate_of_linear at_P.
have choices r a : exists Q : Poly, A a -> candidate r a Q.
  case: (pselect (A a))=> [Aa|outside].
  - have [Q selected] := (at_order r a Aa).2.2.2.2.
    by exists Q.
  by exists 0; move=> Aa; exfalso; exact: outside Aa.
have families r : exists polynomial : X -> Poly, forall a, A a -> candidate r a (polynomial a).
  have [polynomial actual] := choice (choices r).
  by exists polynomial.
have [P selected] := choice families.
pose jet r b x : Y := santilli_taylor_coordinate (P r x) x b.
pose extend r := @isakov_1_extended_coefficients R k l r A (jet r).
pose Q r := @isakov_1_jet_polynomial R k l r (extend r).
have budget r := geometric_error_budget_positive r epsilon0.
have stage r := @isakov_1987_theorem_1_compact_whitney_jet R k l r A (jet r)
  (geometric_error_budget epsilon r) A_measured finite_A
  (@santilli_2_12_chosen_integer_jet R k l A f (P r) r k0 l0 f_measured (at_order r) (selected r))
  (budget r).
have [K data] := choice stage.
have mass r : compact (K r) /\ K r `<=` A /\
    (L (A `\` K r) <= (geometric_error_budget epsilon r)%:E)%E.
  have [compact_K included error _] := data r.
  by split=> //; split=> //; exact: ltW error.
have P_Q r a : K r a -> Q r a = P r a.
  move=> Ka.
  have Aa := (mass r).2.1 a Ka.
  apply: polynomial_function_ext=> x.
  rewrite /Q isakov_1_jet_polynomial_value.
  apply: santilli_2_11_coordinate_taylor_polynomial (selected r a Aa).1 _.
  move=> b br.
  by rewrite /extend isakov_1_extended_coefficients_agree.
have match_orders p q a i : (\bigcap_j K j) a -> (i <= p <= q)%N -> coef (Q p a) i a = coef (Q q a) i a.
  move=> Ca range.
  have Aa := (mass 0%N).2.1 a (Ca 0%N I).
  rewrite (P_Q p a (Ca p I)) (P_Q q a (Ca q I)).
  exact: (@santilli_2_12_integer_coefficients_consistent R k l A f a (fun r => P r a)
    k0 (at_order 0%N a Aa).2.2.2.1 (fun r => selected r a Aa) p q i range).
have first_value a : K 0%N a -> Q 0%N a a = f a.
  move=> Ka; have Aa := (mass 0%N).2.1 a Ka.
  by rewrite (P_Q 0%N a Ka) ((selected 0%N a Aa).2.1 Aa).
have whitney r : is_whitney_jet_family (inner_norm (IP l)) r (Q r) (K r).
  by have [_ _ _ result] := data r; exact: result.
exact: (@mk2_10_10_smooth_agreement_on_intersection R k l A f epsilon K Q epsilon0 mass
  whitney match_orders first_value).
Qed.

End SmoothAgreementFiniteDomain.
