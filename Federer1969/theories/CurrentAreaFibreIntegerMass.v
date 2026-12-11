(** Federer (1969), 4.1.28, p. 385,
    implication (3) to (4): the
    full fibre sum of an unsigned
    characteristic chart has integer length.
    The signed formula of 4.1.25,
    p. 383, puts its nonzero
    terms on the actual unit line;
    absolute summability leaves a finite
    signed integer sum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import ModuleQuotient RealNormUP GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms
  PartialFunctionUP PartialFunctionExtensionUP NonnegativeSum
  CurrentAreaFibreSumUP CurrentAreaFibreSumEvaluations
  CurrentIntegerLineNumericalSum RealIntegerNumericalSum VitaliNonmeasurableSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_area_fibre_integer_mass]:
    the integer coefficient obtained from
    the original full-fibre formula in
    4.1.28(4), p. 385. Its
    original signed coefficients and absolute
    norm sum are intermediate conclusions
    of the characteristic-chart area proof,
    not extra final characterization hypotheses. *)
Theorem current_area_fibre_integer_mass (R : realType)
    (h2 : (1+1 : R) != 0) (I : choiceType) n m
    (f : I -> R_n R n)
    (u : partial_function I (exterior_power (R_n R n) m))
    (w : I -> exterior_power (R_n R n) m) y eta :
  is_partial_function_total_extension u w ->
  @is_current_area_fibre_sum R I n m f u y eta -> eta != 0 ->
  (forall i v, f i = y -> partial_function_graph u i v ->
    exists a : R, @real_integers R a /\
      v = a *: ((@current_vector_mass R h2 n m eta)^-1 *: eta)) ->
  (nonnegative_sum [set i | f i = y]
    (fun i => (@current_vector_mass R h2 n m (w i))%:E) < +oo)%E ->
  exists q : nat, (0 < q)%N /\ @current_vector_mass R h2 n m eta = q%:R.
Proof.
move=> hW hSum hEta hIntegerTerms hFinite.
pose N := @current_vector_mass R h2 n m.
pose hN := @current_vector_mass_real_norm R h2 n m.
pose tau := (N eta)^-1 *: eta.
have hPositive : 0 < N eta by rewrite (real_norm_positive hN.1 hN.2).
have hInverse : 0 < (N eta)^-1 by rewrite invr_gt0.
have hUnit : N tau = 1.
  rewrite /tau /N (real_seminorm_scale hN.1) (ger0_norm (ltW hInverse)).
  exact: mulVf (lt0r_neq0 hPositive).
have hCoefficient i : exists a : R, (f i = y -> w i = a *: tau) /\ @real_integers R a.
  case: (pselect (f i = y)) => hFibre.
  - have [v hValue] := @current_area_fibre_sum_input_domain R I n m f u y eta hSum i hFibre.
    have [a [hA hLine]] := hIntegerTerms i v hFibre hValue.
    exists a; split; last exact hA.
    move=> _; rewrite (hW i v hValue); exact hLine.
  - exists 0; split.
    + by move=> hFibre'; exfalso; exact: hFibre hFibre'.
    + by exists 0%Z; rewrite mulr0z.
have [a hA] := choice hCoefficient.
have hLine i : f i = y -> w i = a i *: tau.
  exact: (hA i).1.
have hInteger i : f i = y -> @real_integers R (a i).
  move=> _; exact: (hA i).2.
have hEvaluations := @current_area_fibre_sum_extension_evaluations R I n m f u w y eta hW hSum.
have [b [hB hValue]] := @current_integer_line_numerical_sum R h2 I n m
  [set i | f i = y] tau eta w a hUnit hLine hInteger hFinite hEvaluations.
have hBNonzero : b != 0.
  apply/eqP => hZero; move: hEta.
  by rewrite hValue hZero scale0r eqxx.
have [q [hQ hAbsolute]] := real_integer_nonzero_absolute_nat hB hBNonzero.
exists q; split; first exact hQ.
change (N eta=q%:R).
transitivity (N (b *: tau)); first by rewrite -hValue.
transitivity (`|b| * N tau); first exact: (real_seminorm_scale hN.1 b tau).
by rewrite hUnit mulr1 hAbsolute.
Qed.
