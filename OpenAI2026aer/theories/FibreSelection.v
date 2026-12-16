(** OpenAI (2026), Lemma 2.7. Select an actual fibre,
    and keep the family of projections fixed. *)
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
From OpenAI2026aer Require Import FibreMatching.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibreSelection.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation H := (Hom E R^o).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hB).
Variable Q : nat.
Local Notation listQ := ('I_Q -> E)%type.

(** Source for [aer_fibre_selection]: blueprint lt:config,
    majority assertion. A weak estimate for the sums of
    half-line tests suffices. The resulting list has exactly
    Q entries, even if some of them coincide. *)
Theorem aer_fibre_selection :
  exists L K C : R, [ /\ 0 < L, 0 < K, 1 <= C &
    forall (X : choiceType) (mu : set X -> \bar R) (U : set X)
      (a : X -> listQ) (b w : R), is_measure mu -> is_regular_measure mu ->
      0 <= b -> ((C*b)%:E < mu U)%E -> aer_linear_tests mu U a L b w ->
      exists x, U x /\
        (mu (U `&` [set y | ~ aer_matches (a y) (a x) (K*w)%R]) <= (C*b)%:E)%E ].
Proof.
have [d [p [L [K [lp kp high lift]]]]] := @aer_list_directions R k Q.
pose C := 1+d%:R*(Q%:R*2) : R.
have c1 : 1 <= C.
  by rewrite /C lerDl; apply: mulr_ge0; [exact: ler0n|apply: mulr_ge0; exact: ler0n].
exists L,K,C; split=> // X mu U a b w mm rm bn large tests.
have low : (b%:E < mu U)%E.
  apply: (le_lt_trans _ large); rewrite lee_fin.
  by have := ler_wpM2r bn c1; rewrite mul1r.
have [B [small good]] := aer_matching_outside mm rm high lift low tests.
have size : (mu B <= (C*b)%:E)%E.
  apply: (le_trans small); by rewrite lee_fin /C [X in _ <= X]mulrDl mul1r -!mulrA lerDr.
have keep : exists x, U x /\ ~ B x.
  apply: contrapT=> no.
  have sub : U `<=` B by move=> x ux; apply: contrapT=> bx; apply: no; exists x.
  by move: large; rewrite ltNge (le_trans (measure_mono mm sub) size).
have [x [ux gx]] := keep.
exists x; split=> //; apply: (le_trans _ size).
apply: (measure_mono mm)=> y [uy bad].
by apply: contrapT=> gy; apply: bad; exact (good y x uy ux gy gx).
Qed.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Variable a : X -> listQ.
Local Notation err U u e := (U `&` [set x | ~ aer_matches (a x) u e]).

(** Source for [aer_matching_overlap]: blueprint lt:config,
    majority configurations on two overlapping balls. *)
Lemma aer_matching_overlap (U V : set X) (u v : listQ) (e f : R) :
  (mu (err U u e) + mu (err V v f) < mu (U `&` V))%E ->
  aer_matches u v (e+f).
Proof.
move=> more; apply: contrapT=> no.
have sub : U `&` V `<=` err U u e `|` err V v f.
  move=> x [ux vx]; case: (pselect (aer_matches (a x) u e))=> xu.
  - right; split=> // xv; apply: no.
    exact (aer_matches_comp (aer_matches_sym xu) xv).
  by left; split.
by move: more; rewrite ltNge (measure_binary_cover mm sub).
Qed.
End FibreSelection.
