(** Kolasiński, proof of Lemma 10.10. Intersect the compact sets
    bearing finite Whitney jets, using a summable measure budget.
    The common derivatives on the intersection give a Whitney
    field of every order to which Whitney's Theorem I applies. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureIndexedCover
  NonnegativeSum GeometricErrorBudget ContinuousMultilinearUP ContinuousMultilinearSealed NormRegularity
  NormHigherDifferentialUP NormHigherSymmetricFormUP PolynomialFunctions PolynomialRepresentations
  PolynomialTaylor PolynomialTaylorExactExpansion PolynomialDiagonalNorm SymmetricPolynomialEvaluation WhitneyModulusUP.
From Whitney1934 Require Import InfiniteExtensionTheorem.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothAgreementIntersection.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R k).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (IP k)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y (N k) (N l) (hN k) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y (N k) (N l) (hN k) (hN l)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation LM := (@euclidean_lebesgue_is_measure R k).
Local Notation Poly := (PolynomialFunction E Y).
Local Notation coef := (polynomial_taylor_coefficient (K:=R)).
Variables (A : set X) (f : E -> Y).

Theorem mk2_10_10_smooth_agreement_on_intersection (epsilon : R)
    (K : nat -> set X) (P : nat -> X -> Poly) :
  0 < epsilon ->
  (forall j, compact (K j) /\ K j `<=` A /\
    (L (A `\` K j) <= (geometric_error_budget epsilon j)%:E)%E) ->
  (forall j, is_whitney_jet_family (N l) j (P j) (K j)) ->
  (forall p q a i, (\bigcap_j K j) a -> (i <= p <= q)%N -> coef (P p a) i a = coef (P q a) i a) ->
  (forall a, K 0%N a -> P 0%N a a = f a) ->
  exists (C : set X) (g : E -> Y),
    [ /\ compact C, C `<=` A, (L (A `\` C) < epsilon%:E)%E,
      norm_class_all_orders (hN k) (hN l) setT g & forall a, C a -> g a = f a ].
Proof.
move=> epsilon0 stages jets compatible values.
pose C := \bigcap_j K j.
have incl j : C `<=` K j by move=> a Ca; exact: (Ca j I).
have closed_C : closed C.
  apply: closed_bigI=> j _.
  exact: (compact_closed (@metric_hausdorff R X) (stages j).1).
have compact_C := @subclosed_compact X C (K 0%N) closed_C (stages 0%N).1 (incl 0%N).
have loss_cover : A `\` C `<=` \bigcup_j (A `\` K j).
  move=> a [Aa off_C].
  have [j off_j] : exists j, ~ K j a.
    apply: contrapT=> none; apply: off_C=> j _.
    by apply: contrapT=> off_j; apply: none; exists j.
  by exists j; [exact: I | split].
have loss := @measure_indexed_cover R X nat L LM _ setT _ (countableP _) loss_cover.
have sum_bound : (nonnegative_sum setT (fun j => L (A `\` K j)) <= (epsilon/2)%:E)%E.
  apply: le_trans _ (geometric_error_sum_bound epsilon0).
  by apply: nonnegative_sum_mono=> j _; exact: (stages j).2.2.
have loss_small : (L (A `\` C) < epsilon%:E)%E.
  apply: le_lt_trans (le_trans loss sum_bound) _.
  by rewrite lte_fin ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have jets_C j : is_whitney_jet_family (N l) j (P j) C.
  have [_ [degree moduli]] := jets j.
  split=> //; split.
  - by move=> a Ca; exact: degree a (incl j a Ca).
  by move=> D D_C; exact: moduli D (subset_trans D_C (incl j)).
have [g [smooth derives]] := @whitney_1934_theorem_I_infinite R k Y (N l) (hN l) C P jets_C compatible.
exists C, g; split=> //.
- exact: subset_trans (incl 0%N) (stages 0%N).2.1.
move=> a Ca.
have [z [[_ value_z] evaluates]] := derives a 0%N 0%N Ca (leqnn _).
pose zero_args : {ffun 'I_0 -> E} := [ffun => 0].
have diff_value := evaluates zero_args.
have zero_tuple : [tuple zero_args i | i < 0] = [tuple (0:E) | i < 0].
  by apply: eq_from_tnth=> i; case: i.
rewrite value_z zero_tuple in diff_value.
have degree0 := (jets_C 0%N).2.1 a Ca.
have taylor := @polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y (P 0%N a) 0%N a 0 degree0.
rewrite addr0 big_ord_recl big_ord0 addr0 sform_polynomial_diagonal_value /= invr1 scale1r in taylor.
exact: (etrans diff_value (etrans (esym taylor) (values a (incl 0%N a Ca)))).
Qed.

End SmoothAgreementIntersection.
