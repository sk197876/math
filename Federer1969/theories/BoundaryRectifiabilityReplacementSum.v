(** Federer (1969), 4.2.15, p. 413, last display: the error of the
    replacement Q = sum_i (psi_j o g)_# T_i of T restricted to
    psi_j(K_j).  For a finite disjoint measurable family s of sets
    and currents Q_A with M(T restricted to A - Q_A) <= e_A,
    M(T - sum_A Q_A) <= ||T||(R^n ~ union s) + sum_A e_A,
    by the finite partition law of 4.1.7, p. 356. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentMassSealed
  CurrentMassBasic CurrentMassUP CurrentMassFiniteAlgebra
  CurrentMassFiniteSumBound CurrentMassRepresentation
  CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionWhole
  CurrentMeasurableFinitePartitionMass MeasureUP MeasureBasic
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityFiniteFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReplacementSum.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation hm := (measurable_restriction_variation_measure hT).
Local Notation restrict A hA :=
  (@current_measurable_restriction R h2 n m U hU T hT A hA).
Variable s : seq (set UT).
Hypothesis hsMeasurable : forall A, A \in s -> measure_measurable mu A.
Hypothesis hsUniq : uniq s.
Hypothesis hsDisjoint : forall A B, A \in s -> B \in s -> A != B ->
  A `&` B = set0.
Variable Q : set UT -> C.
Variable e : set UT -> R.
Hypothesis hQ : forall A (hA : measure_measurable mu A), A \in s ->
  (M (restrict A hA - Q A) <= (e A)%:E)%E.
Hypothesis hFinite : (M T < +oo)%E.

Local Notation N := (size s).

(** Source for [restriction_family_replacement_mass]: Federer
    4.2.15, p. 413, last display, through the partition law of
    4.1.7, p. 356: M(T - sum_A Q_A) <= ||T||(remainder) +
    sum_A e_A. *)
Theorem restriction_family_replacement_mass :
  (M (T - \sum_(A <- s) Q A) <=
    (fine (mu (ball_family_remainder s)) + \sum_(A <- s) e A)%:E)%E.
Proof.
pose P i := ball_family_piece (s:=s) i.
pose hP i := ball_family_piece_measurable hsMeasurable i.
pose S i := restrict (P i) (hP i).
have [hSum _] := @current_measurable_finite_partition_mass R h2 n m U hU
  T hT _ P hP (ball_family_partition hT hsUniq hsDisjoint).
pose q (i : 'I_N.+1) : C :=
  if (i < N)%N then Q (nth set0 s i) else 0.
pose a (i : 'I_N.+1) : R :=
  if (i < N)%N then e (nth set0 s i) else fine (mu (ball_family_remainder s)).
have hQsum : \sum_(A <- s) Q A = \sum_i q i.
  rewrite big_ord_recr /= /q ltnn addr0 (big_nth set0) big_mkord.
  by apply: eq_bigr => i _ /=; rewrite ltn_ord.
have hAsum : \sum_(A <- s) e A + fine (mu (ball_family_remainder s)) =
    \sum_i a i.
  rewrite big_ord_recr /= /a ltnn (big_nth set0) big_mkord.
  by congr (_ + _); apply: eq_bigr => i _ /=; rewrite ltn_ord.
have hDiff : T - \sum_(A <- s) Q A = \sum_i (S i - q i).
  by rewrite hQsum {1}hSum sumrB.
rewrite hDiff addrC hAsum.
apply: current_mass_finite_sum_bound => i.
rewrite /S /q /a; case: ifP => hi.
  have hin : nth set0 s i \in s by exact: mem_nth.
  have hPi : P i = nth set0 s i by rewrite /P /ball_family_piece hi.
  rewrite (@current_measurable_restriction_set_congruence R h2 n m U hU T hT
    _ _ (hP i) (hsMeasurable hin) hPi).
  exact: hQ.
rewrite subr0 current_measurable_restriction_mass.
have hPi : P i = ball_family_remainder s by rewrite /P /ball_family_piece hi.
rewrite hPi fineK // ge0_fin_numE; last exact: measure_nonnegative hm _.
apply: le_lt_trans (measure_mono hm (subsetT _)) _.
by rewrite -(@current_represented_mass_total R h2 n m U hU T hT).
Qed.
End ReplacementSum.
