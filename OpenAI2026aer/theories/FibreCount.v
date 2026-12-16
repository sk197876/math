(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Count the fibres with the coefficients of Allard's series. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import CountingMeasure NonnegativeSum NonnegativeSumScale
  NonnegativeSumExtendedScale NonnegativeSumSupport PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialMappingMultiplicity.
From Allard Require Import AllardLinearFibreMultiplicity AllardIntegralDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section FibreCount.
Variables (R : realType) (X : choiceType) (Y : Type).
Variables (p : X -> Y) (A : nat -> set X) (c : nat -> nat).
Local Notation f i := (partial_function_source_restrict (A i) (partial_function_total p)).
Local Notation count i y := (@partial_mapping_multiplicity R _ _ (f i) y).
Local Notation k i := (((c i)%:R : R)%:E).

(** Source for [aer_fibre_count]: blueprint lt:jacobian,
    item:lt:jac:count. On each sheet use counting measure on the
    fibre. The coefficient is the positive integer of Allard
    (1972), 3.5, p. 431. *)
Definition aer_fibre_count y :=
  nonnegative_sum [set: nat] (fun i => k i * count i y).

(** Source for [aer_fibre_count_nonnegative]: blueprint
    lt:jacobian, item:lt:jac:count. *)
Lemma aer_fibre_count_nonnegative y : 0 <= aer_fibre_count y.
Proof. exact: nonnegative_sum_nonnegative. Qed.

(** Source for [aer_fibre_count_points]: blueprint lt:jacobian,
    item:lt:jac:count. Regroup the terms at a fixed image point
    by Allard (1972), 3.5(3), pp. 432–433. *)
Lemma aer_fibre_count_points y :
  aer_fibre_count y =
    nonnegative_sum [set x | p x = y] (fun x =>
      nonnegative_sum [set: nat] (fun i => if x \in A i then k i else 0)).
Proof.
rewrite -(@allard_fibre_series_multiplicity R X Y p A (fun i => (c i)%:R) y);
  last by move=> i; rewrite ler0n.
apply: nonnegative_sum_ext=> i _; congr (_ * _).
rewrite /partial_mapping_multiplicity /partial_mapping_fibre.
congr (counting_measure _); apply/seteqP; split=> x [a b]; by split.
Qed.

(** Source for [aer_fibre_count_integer]: blueprint lt:jacobian,
    item:lt:jac:count. A finite count excludes an infinite fibre
    on each sheet. Apply the natural series lemma of Allard 3.5(1)(c). *)
Theorem aer_fibre_count_integer y :
  (forall i, (0 < c i)%N) -> aer_fibre_count y < +oo ->
  exists d : nat, aer_fibre_count y = (d%:R : R)%:E.
Proof.
move=> positive finite.
have value i : exists d : nat, k i * count i y = (d%:R : R)%:E.
  pose B := partial_mapping_fibre (f i) y.
  have finite_B : finite_set B.
    apply: contrapT=> infinite.
    have hi := le_lt_trans (@nonnegative_sum_term R (Choice.clone nat _) setT
      (fun j => k j * count j y) i I) finite.
    have zero : 0 < k i by rewrite lte_fin ltr0n.
    by rewrite /partial_mapping_multiplicity (@counting_measure_infinite R X B infinite)
      muleC (gt0_mulye zero) ltxx in hi.
  exists (c i * #|` fset_set B|)%N.
  by rewrite /partial_mapping_multiplicity -/B -{1}(fset_setK finite_B)
    counting_measure_finite -EFinM natrM.
have [d values] := choice value.
have total : aer_fibre_count y = nonnegative_sum [set: nat] (fun i => (d i)%:R%:E).
  by apply: nonnegative_sum_ext=> i _; exact: values.
rewrite total in finite *; exact: allard_natural_sum finite.
Qed.
End FibreCount.
