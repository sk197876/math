(** Federer (1969), 4.2.15, p. 412: the mass estimate for the
    modified current R_rho = T + sum_i [S_i - T restricted to
    B(a_i,r_i)], here for finitely many disjoint balls and tested on
    a single form phi with M(phi) <= 1.  If (T restricted to
    A)(phi) <= ||T||(A) / 2 for each set A of a finite disjoint
    measurable family s, then
    T(phi) <= M(T) - (1/2) sum_(A in s) ||T||(A).
    The restriction of T to the complement of the union is
    estimated by its mass, by the finite partition law of 4.1.7,
    p. 356. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentMassSealed
  CurrentMassBasic CurrentMassUP CurrentGlobalComassSealed
  CurrentMassRepresentation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentMeasurableFinitePartitionMass CurrentPointEvaluation MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSplit
  MeasureFiniteClosure MeasureCountableClosure
  BoundaryRectifiabilityBallSlice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteFamily.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation hm := (measurable_restriction_variation_measure hT).
Local Notation restrict A hA :=
  (@current_measurable_restriction R h2 n m U hU T hT A hA).
Variable Mt : R.
Hypothesis hMt : M T = Mt%:E.
Variable phi : DT.
Hypothesis hphi : (@CurrentGlobalComass.value R h2 n m U
  (@current_test_value R h2 n U hU m phi) <= 1)%E.
Variable s : seq (set UT).
Hypothesis hsMeasurable : forall A, A \in s -> measure_measurable mu A.
Hypothesis hsUniq : uniq s.
Hypothesis hsDisjoint : forall A B, A \in s -> B \in s -> A != B ->
  A `&` B = set0.
Hypothesis hsBound : forall A (hA : measure_measurable mu A), A \in s ->
  action (restrict A hA) phi <= fine (mu A) / 2.

Local Notation N := (size s).

(** Source for [ball_family_remainder]: the complement of the union of
    the family, R^n ~ union of the B(a_i,r_i), Federer 4.2.15,
    p. 412. *)
Definition ball_family_remainder : set UT :=
  ~` (\bigcup_j nth set0 s j).

(** Source for [ball_family_piece]: the i-th member of the partition of
    the domain formed by the family and its remainder, 4.1.7,
    p. 356. *)
Definition ball_family_piece (i : 'I_N.+1) : set UT :=
  if (i < N)%N then nth set0 s i else ball_family_remainder.

Lemma ball_family_nth_measurable j : measure_measurable mu (nth set0 s j).
Proof.
case: (ltnP j N) => hj; first exact: hsMeasurable (mem_nth _ hj).
rewrite nth_default //; exact: measure_measurable_empty hm.
Qed.

Lemma ball_family_piece_measurable i :
  measure_measurable mu (ball_family_piece i).
Proof.
rewrite /ball_family_piece; case: ifP => _.
  exact: ball_family_nth_measurable.
apply: measure_measurable_complement.
have := @measure_measurable_sequence_union R UT mu hm (nth set0 s)
  ball_family_nth_measurable.
by [].
Qed.

Lemma ball_family_nth_injective i j : (i < N)%N -> (j < N)%N ->
  forall x, nth set0 s i x -> nth set0 s j x -> i = j.
Proof.
move=> hi hj x hxi hxj.
case: (eqVneq (nth set0 s i) (nth set0 s j)) => [hEq|hNe].
  by apply/eqP; rewrite -(nth_uniq set0 hi hj hsUniq) hEq.
have := hsDisjoint (mem_nth _ hi) (mem_nth _ hj) hNe.
by move/seteqP => [/(_ x (conj hxi hxj))].
Qed.

Lemma ball_family_partition :
  measure_almost_everywhere mu
    [set x | exists i, ball_family_piece i x /\
      forall k, ball_family_piece k x -> k = i].
Proof.
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)).
move=> x _ /=.
case: (pselect (exists j, (j < N)%N /\ nth set0 s j x)) => [[j [hj hx]]|hNo].
  have hjN : (j < N.+1)%N by rewrite ltnS ltnW.
  exists (Ordinal hjN); split; first by rewrite /ball_family_piece /= hj.
  move=> k; rewrite /ball_family_piece; case: ifP => hk hkx.
    by apply: val_inj => /=; exact: ball_family_nth_injective hk hj x hkx hx.
  by exfalso; apply: hkx; exists j.
exists ord_max; split.
  rewrite /ball_family_piece /= ltnn => -[j _ hjx]; apply: hNo; exists j.
  split=> //; rewrite ltnNge; apply/negP => hj.
  by move: hjx; rewrite nth_default.
move=> k; rewrite /ball_family_piece; case: ifP => hk hkx.
  by exfalso; apply: hNo; exists k.
apply: val_inj => /=; apply/eqP; rewrite eqn_leq -ltnS ltn_ord /=.
by rewrite leqNgt hk.
Qed.

(** Source for [restriction_family_action_bound]: Federer 4.2.15,
    p. 412: T(phi) <= M(T) - (1/2) sum_A ||T||(A) for a finite
    disjoint measurable family on which T restricted to A has
    (T restricted to A)(phi) <= ||T||(A)/2. *)
Theorem restriction_family_action_bound :
  action T phi <= Mt - (\sum_(A <- s) fine (mu A)) / 2.
Proof.
pose S i := restrict (ball_family_piece i) (ball_family_piece_measurable i).
have [hSum hMass] := @current_measurable_finite_partition_mass R h2 n m U hU
  T hT _ ball_family_piece ball_family_piece_measurable
  ball_family_partition.
pose x i := fine (mu (ball_family_piece i)).
have hFin i : mu (ball_family_piece i) = (x i)%:E.
  have h0 := measure_nonnegative hm (ball_family_piece i).
  rewrite /x fineK // ge0_fin_numE //.
  apply: (le_lt_trans (measure_mono hm (subsetT _))).
  by rewrite -(@current_represented_mass_total R h2 n m U hU T hT) hMt ltry.
have hMS i : M (S i) = (x i)%:E.
  by rewrite current_measurable_restriction_mass hFin.
have hMtSum : Mt = \sum_i x i.
  apply: EFin_inj; rewrite -hMt hMass -sumEFin.
  by apply: eq_bigr => i _; exact: hMS.
have hAct : action T phi = \sum_i action (S i) phi.
  by rewrite -current_value_finite_sum -hSum.
have hLast : action (S ord_max) phi <= x ord_max.
  have := @current_mass_unit_test_upper R h2 n m U hU (S ord_max) phi hphi.
  by rewrite hMS lee_fin.
have hEach (i : 'I_N) :
    action (S (widen_ord (leqnSn N) i)) phi <=
    x (widen_ord (leqnSn N) i) / 2.
  apply: hsBound.
  by rewrite /ball_family_piece /= ltn_ord; exact: mem_nth (ltn_ord i).
have hsum : \sum_(A <- s) fine (mu A) =
    \sum_(i < N) x (widen_ord (leqnSn N) i).
  rewrite (big_nth set0) big_mkord; apply: eq_bigr => i _.
  by rewrite /x /ball_family_piece /= ltn_ord.
have h1 : \sum_(i < N) action (S (widen_ord (leqnSn N) i)) phi <=
    \sum_(i < N) (x (widen_ord (leqnSn N) i) / 2).
  by apply: ler_sum => i _; exact: hEach.
rewrite -mulr_suml in h1.
rewrite hAct hMtSum hsum !big_ord_recr /=.
lra.
Qed.
End FiniteFamily.
