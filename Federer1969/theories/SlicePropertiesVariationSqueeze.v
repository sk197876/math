(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion: an abstract
    squeeze for "integral ||<T,f,y>|| (v) dL^n y = ||T restricted f^#
    Omega|| (v)" in the case of characteristic functions v = 1_A.

    Federer deduces the fourth conclusion "in case 0 <= v in D^0(U)
    through replacement of T by T restricted v, then in general through
    linearity and approximation".  This file isolates the measure
    theoretic part of an alternative route to the case of Borel sets A
    (a divergence in the route, recorded in PROGRESS.md): let lam be a
    measure on Y, m(y) (= ||<T,f,y>||) and sigma (= ||T restricted f^#
    Omega||) set functions on Z (= U) which are additive on a class P
    of sets closed under complements, sigma finite and outer regular
    with respect to a class O (the open sets).  If

      integral^* m(y)(W) dlam y <= sigma(W)  for W in O,
      sigma(Z) <= integral_* m(y)(Z) dlam y,

    then y |-> m(y)(A) is lam integrable with integral sigma(A) for
    every A in P.  Proof: outer regularity gives the upper bound for A;
    the upper bound for the complement of A, additivity and 2.4.2-2.4.3
    give the lower bound; measurability follows from
    measure_bounds_equal_measurable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  ExtendedRealPartial PartialFunctionUP PartialFunctionBasic
  PartialFunctionPair PartialFunctionPostcomposition
  PartialFunctionBinaryOperation PartialExtendedArithmetic
  PartialExtendedOrderLoci MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralBoundsOrder MeasureIntegralNegation
  MeasureUpperIntegralSubadditive MeasureUpperIntegralMonotone
  MeasureUpperIntegralNonnegative SlicePropertiesBoundsMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [slice_squeeze_negate]: supporting identity -(x + w) +
    w = -x for real x, w, in the proof detail for Federer 4.3.2 (2),
    p. 439, fourth conclusion. *)
Lemma slice_squeeze_negate (R : realType) (x w : R) :
  - (x%:E + w%:E) + w%:E = - x%:E.
Proof.
have -> : - (x%:E + w%:E) + w%:E = (- (x + w) + w)%:E by [].
by rewrite opprD addrNK.
Qed.

Section SliceVariationSqueeze.
Variables (R : realType) (Y Z : choiceType) (lam : set Y -> \bar R).
Hypothesis hlam : is_measure lam.
Variables (m : Y -> set Z -> \bar R) (sigma : set Z -> \bar R).
Variables (P O : set (set Z)).
Hypothesis hPT : P setT.
Hypothesis hPc : forall A, P A -> P (~` A).
Hypothesis hm0 : forall y A, 0 <= m y A.
Hypothesis hmfin : forall y, m y setT < +oo.
Hypothesis hmmono : forall y A B, A `<=` B -> m y A <= m y B.
Hypothesis hmadd : forall y A, P A -> m y A + m y (~` A) = m y setT.
Hypothesis hs0 : forall A, 0 <= sigma A.
Hypothesis hsfin : sigma setT < +oo.
Hypothesis hsadd : forall A, P A -> sigma A + sigma (~` A) = sigma setT.
Hypothesis hout : forall A, P A -> forall e : R, (0 < e)%R ->
  exists W, O W /\ A `<=` W /\ sigma W <= sigma A + e%:E.
Hypothesis hup : forall W, O W -> measure_upper_integral lam
  (partial_function_total (fun y => m y W)) <= sigma W.
Hypothesis htot : sigma setT <= measure_lower_integral lam
  (partial_function_total (fun y => m y setT)).

Local Notation I A :=
  (partial_function_total ((fun y => m y A) : Y -> extended_real_line R)).

(** Source for [slice_squeeze_mono]: monotonicity of the upper
    integral, Federer 2.4.2, p. 81, as used in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_squeeze_mono (g h : Y -> \bar R) : (forall y, g y <= h y) ->
  measure_upper_integral lam (partial_function_total
    (g : Y -> extended_real_line R)) <=
  measure_upper_integral lam (partial_function_total
    (h : Y -> extended_real_line R)).
Proof.
move=> hgh; apply: (measure_upper_integral_monotone hlam).
apply: (measure_almost_everywhere_mono hlam _
  (measure_almost_everywhere_true hlam))=> y _.
by exists (g y), (h y); split=> //; split=> //; exact: hgh.
Qed.

(** Source for [slice_squeeze_sigma_fin]: sigma(A) is finite and at
    most sigma(Z), Federer 4.3.2 (2), p. 439 (finite total mass).
    Supporting lemma. *)
Lemma slice_squeeze_sigma_fin A : P A ->
  sigma A \is a fin_num /\ sigma A <= sigma setT.
Proof.
move=> hA; have hle : sigma A <= sigma setT.
  by rewrite -(hsadd hA); exact: leeDl (hs0 _).
by split=> //; rewrite ge0_fin_numE // (le_lt_trans hle hsfin).
Qed.

(** Source for [slice_squeeze_upper]: the upper bound for A in P, from
    the open sets W containing A (outer regularity), Federer 4.3.2 (2),
    p. 439, fourth conclusion.  Supporting lemma. *)
Lemma slice_squeeze_upper A : P A -> measure_upper_integral lam (I A) <=
  sigma A.
Proof.
move=> hA; apply/lee_addgt0Pr=> e he.
have [W [hW [hAW hsW]]] := hout hA he.
apply: (le_trans _ hsW); apply: (le_trans _ (hup hW)).
by apply: slice_squeeze_mono=> y; exact: hmmono.
Qed.

(** Source for [slice_squeeze_lower]: the lower bound for A in P, from
    the upper bound for the complement and the total identity, Federer
    4.3.2 (2), p. 439, fourth conclusion.  Supporting lemma. *)
Lemma slice_squeeze_lower A : P A -> sigma A <=
  measure_lower_integral lam (I A).
Proof.
move=> hA; have hC := hPc hA.
have [hfA _] := slice_squeeze_sigma_fin hA.
have [hfC _] := slice_squeeze_sigma_fin hC.
have [hfT _] := slice_squeeze_sigma_fin hPT.
have hT : measure_lower_integral lam (I setT) = sigma setT.
  apply/eqP; rewrite eq_le htot andbT.
  apply: (le_trans _ (slice_squeeze_upper hPT)).
  exact: measure_lower_integral_le_upper.
have hNT : measure_upper_integral lam (partial_extended_function_negate
    (I setT)) = - sigma setT.
  by rewrite -hT measure_lower_integral_negation // oppeK.
have hUC := slice_squeeze_upper hC.
have hUC0 : 0 <= measure_upper_integral lam (I (~` A)).
  apply: (measure_upper_integral_nonnegative hlam).
  apply: (measure_almost_everywhere_mono hlam _
    (measure_almost_everywhere_true hlam))=> y _.
  by exists (m y (~` A)); split.
have hCfin : sigma (~` A) < +oo by move: hfC; rewrite fin_numElt=> /andP[].
have hfUC : measure_upper_integral lam (I (~` A)) \is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hUC hCfin).
have hNfin : - sigma setT \is a fin_num by rewrite fin_numN.
have hsub : measure_upper_integral lam (partial_extended_function_add
    (partial_extended_function_negate (I setT)) (I (~` A))) <=
    - sigma setT + measure_upper_integral lam (I (~` A)).
  apply: (measure_upper_integral_subadditive hlam).
    by rewrite hNT /extended_add fin_num_adde_defr.
  by rewrite -(fineK hfT) -(fineK hfUC) -EFinN -EFinD ltry.
have hmono : measure_upper_integral lam (partial_extended_function_negate
    (I A)) <= measure_upper_integral lam (partial_extended_function_add
    (partial_extended_function_negate (I setT)) (I (~` A))).
  apply: (measure_upper_integral_monotone hlam).
  apply: (measure_almost_everywhere_mono hlam _
    (measure_almost_everywhere_true hlam))=> y _.
  have hfin B : m y B \is a fin_num.
    rewrite ge0_fin_numE //; apply: (le_lt_trans _ (hmfin y)).
    exact: hmmono.
  exists (- m y A), (- m y setT + m y (~` A)); split.
    by exists (m y A).
  split; last first.
    rewrite -(hmadd y hA) -(fineK (hfin A)) -(fineK (hfin (~` A))).
    by rewrite slice_squeeze_negate lexx.
  exists (- m y setT, m y (~` A)); split; last split=> //.
    by split=> //; exists (m y setT).
  by rewrite /=; apply: fin_num_adde_defl; exact: hfin.
rewrite measure_lower_integral_negation // leeNr.
apply: (le_trans hmono); apply: (le_trans hsub).
apply: (le_trans (leeD2l _ hUC)).
by rewrite -(hsadd hA) -(fineK hfA) -(fineK hfC) slice_squeeze_negate lexx.
Qed.

(** Source for [slice_squeeze_integral]: the squeeze conclusion,
    Federer 4.3.2 (2), p. 439, fourth conclusion, for characteristic
    functions of sets in P: y |-> m(y)(A) is lam integrable in the
    sense of 2.4.2, p. 81, with integral sigma(A).  Supporting lemma
    (abstract form; see the header). *)
Theorem slice_squeeze_integral A : P A -> is_measure_integral lam (I A)
  (sigma A).
Proof.
move=> hA; have [hfA _] := slice_squeeze_sigma_fin hA.
have hU := slice_squeeze_upper hA; have hL := slice_squeeze_lower hA.
have hLU := measure_lower_integral_le_upper hlam (I A).
have hu : measure_upper_integral lam (I A) = sigma A.
  by apply/eqP; rewrite eq_le hU (le_trans hL hLU).
have hl : measure_lower_integral lam (I A) = sigma A.
  by apply/eqP; rewrite eq_le hL (le_trans hLU hU).
split.
  rewrite -(fineK hfA) in hu hl.
  by apply: (measure_bounds_equal_measurable hlam); [exact: hu|exact: hl].
split; [rewrite -hu|rewrite -hl].
  exact: measure_upper_integral_specification.
exact: measure_lower_integral_specification.
Qed.

End SliceVariationSqueeze.
