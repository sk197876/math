(** OpenAI (2026), Lemma 2.7. Selection of one configuration
    from the weak estimates for a finite set of directions. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RegularMeasureContinuity
  ExtendedRealLimitBounds RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import SuperlevelLimit.
From OpenAI2026aer Require Import ScalarOrder OrderInterval.
From Federer Require Import MeasureFiniteUnionBound.
From OpenAI2026aer Require Import RankConcentration.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import NormalList ListMatching ListDirections OrderedFibres.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibreMatching.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation H := (Hom E R^o).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hB).
Variable Q : nat.
Local Notation listQ := ('I_Q -> E)%type.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypotheses (mm : is_measure mu) (rm : is_regular_measure mu).
Variable U : set X.
Variable a : X -> listQ.

(** Source for [aer_linear_tests]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The norm bound on the
    directions is chosen before the fibres. *)
Definition aer_linear_tests (L b w : R) :=
  forall p : H, (forall v, `|p v| <= L*N v) ->
    aer_rank_tests mu U (fun x j => p (a x j)) b w.

(** Source for [aer_matching_outside]: blueprint lt:config.
    All pairs outside one exceptional set can be matched.
    The projection used for the matching can depend on the pair. *)
Lemma aer_matching_outside (d : nat) (p : 'I_d -> H) (L K b w : R) :
  (forall i x, `|p i x| <= L*N x) ->
  (forall (u v : listQ) (e : R),
    (forall i, exists q : 'S_Q, forall j, `|p i (u j)-p i (v (q j))| <= e) ->
    aer_matches u v (K*e)) ->
  (b%:E < mu U)%E -> aer_linear_tests L b w ->
  exists B : set X, (mu B <= (d%:R*(Q%:R*(2*b)))%:E)%E /\
    forall x y, U x -> U y -> ~ B x -> ~ B y -> aer_matches (a x) (a y) (K*w).
Proof.
move=> high lift large tests.
have [B bounds] := choice (fun i =>
  aer_ordered_fibres mm rm large (tests (p i) (high i))).
exists (\bigcup_i B i); split.
- exact (aer_rank_union mm (fun i => (bounds i).1)).
move=> x y ux uy gx gy; apply: lift=> i.
apply: ((bounds i).2 x y ux uy).
- by move=> bad; apply: gx; exists i.
by move=> bad; apply: gy; exists i.
Qed.
End FibreMatching.
