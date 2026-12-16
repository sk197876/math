(** OpenAI (2026), Lemma 8.1. Identification of the common integer. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  MetricClosedBalls FiniteSeparatedMetricNetUP EuclideanClosedBallCompact EuclideanUniformBallPacking
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import ScalarPropagation.
From Federer Require Import HausdorffMeasure MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.
Local Open Scope ring_scope.

Section InwardInteger.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Variables (t l : R) (k : nat) (z : 'I_k -> X).
Hypotheses (tn : 0 <= t) (lp : 0 < l) (inside : forall i, N (z i) <= t)
  (cover : forall x : X, N x <= t -> exists i, mdist (z i) x <= l/2).


(** Source for [aer_inward_step]: blueprint eq:in:localscalar.
    Move one mesh toward the origin. A new centre is at most
    one and a half meshes from the old centre, and its radius
    has decreased by at least half a mesh. *)
Lemma aer_inward_step i :
  l <= N (z i) ->
  exists j, mdist (z i) (z j) <= 2* l /\ N (z j) <= N (z i)-l/2.
Proof.
move=> high.
pose a := N (z i).
have ap : 0 < a := lt_le_trans lp high.
have le : 0 <= (a-l)/a by rewrite divr_ge0 ?subr_ge0 // ltW.
pose x := ((a-l)/a) *: z i.
have nx : N x = a-l by rewrite /x inner_normZ (ger0_norm le) divfK ?gt_eqF.
have close : mdist (z i) x = l.
  have eqn : 1-(a-l)/a = l/a by rewrite mulrBl divff ?gt_eqF // subKr.
  rewrite inner_metric_distanceE /x -[X in X-_]scale1r -scalerBl eqn inner_normZ.
  by rewrite (gtr0_norm (divr_gt0 lp ap)) divfK ?gt_eqF.
have tx : N x <= t by rewrite nx; have hi : a <= t := inside i; move: lp; lra.
have [j near] := @cover _ tx.
exists j; split.
- have tri := metric_triangle (z i) x (z j).
  rewrite close (metric_sym x) in tri; move: lp; lra.
have diff := inner_norm_reverse_triangle hB (z j) x.
rewrite inner_metric_distanceE in near.
move: (le_trans diff near); rewrite ler_norml nx /a=> /andP[_ hi]; lra.
Qed.

(** Source for [aer_inward_common]: blueprint lt:scalar and eq:in:localscalar.
    Join each centre to a fixed half ball containing the origin.
    Induct on the radius in units of half the mesh. *)
Theorem aer_inward_common (q : 'I_k -> nat) :
  (forall i j, mdist (z i) (z j) <= 2* l -> q i = q j) ->
  exists Q, forall i, q i = Q.
Proof.
move=> overlap.
have zero : N 0 <= t by rewrite inner_norm0.
have [j close] := @cover 0 zero.
exists (q j).
have near i (lo : N (z i) <= l) : q i = q j.
  apply: overlap.
  have tri := metric_triangle (z i) 0 (z j).
  by rewrite (metric_sym (0:X)) (inner_metric_distanceE (z i) 0) subr0 in tri; move: lp; lra.
have bound (u : nat) : forall i, N (z i) <= u%:R*(l/2) -> q i = q j.
  elim: u=> [|u ih] i.
  - rewrite mul0r=> hi; exact (near i (le_trans hi (ltW lp))).
  rewrite -addn1 natrD mulrDl mul1r=> hi.
  case: (leP l (N (z i)))=> high; last exact (near i (ltW high)).
  have [v [small drop]] := aer_inward_step high.
  rewrite (overlap _ _ small).
  by apply: ih; lra.
have hp : 0 < l/2 by move: lp; lra.
pose u := Num.Def.archi_bound (t/(l/2)).
have lo : t/(l/2) < u%:R := archi_boundP (divr_ge0 tn (ltW hp)).
rewrite ltr_pdivrMr // in lo.
move=> i; exact (bound u i (le_trans (inside i) (ltW lo))).
Qed.

Variable n : nat.
Local Notation hA := (@euclidean_inner_productP R n).
Local Notation Y := (inner_metric_space hA).
Local Notation Ha := (@hausdorff_measure R Y m).
Variable psi : X -> Y.
Variable count : Y -> \bar R.
Local Notation ball i s := (psi @` [set x : X | mdist (z i) x < s]).
Local Notation ex := (fun (i : 'I_k) (q : 'I_k -> nat) =>
  ball i (4* l) `&` [set y | count y <> ((q i)%:R)%:E]).

(** Source for [aer_inward_equal_counts]: blueprint eq:in:localscalar.
    In physical coordinates the intersection contains the ball
    of one mesh about the first centre. Compare its reference
    volume with the two exceptional volumes. *)
Theorem aer_inward_equal_counts (q : 'I_k -> nat) (b c : R) :
  2*b < c ->
  (forall i, ((c* l^+m)%:E <= Ha (ball i l))%E) ->
  (forall i, (Ha (ex i q) <= (b* l^+m)%:E)%E) ->
  exists Q, forall i, q i = Q.
Proof.
move=> small volume bad.
apply: aer_inward_common=> i j near.
have sub : ball i l `<=` ball i (4* l) `&` ball j (4* l).
  move=> y [x inside0 <-].
  have low : mdist (z i) x < l := inside0.
  split; exists x=> //=.
  - by apply: (lt_trans low); move: lp; lra.
  have tri := metric_triangle (z j) (z i) x.
  rewrite (metric_sym (z j) (z i)) in tri.
  by apply: (le_lt_trans tri); move: lp; lra.
apply: (@aer_scalar_overlap R m n count (ball i (4* l)) (ball j (4* l)) (q i) (q j)).
apply: (le_lt_trans (leeD (bad i) (bad j))).
apply: (lt_le_trans _ (le_trans (volume i)
  (measure_mono (@hausdorff_measure_is_measure R Y m) sub))).
rewrite -EFinD lte_fin -mulrDl ltr_pM2r ?exprn_gt0 //.
lra.
Qed.

(** Source for [aer_inward_selected_integer]: blueprint eq:in:localscalar.
    The local mass bound for the selected count grows at most
    linearly with that count. Absorb this dependence before
    using integrality. *)
Theorem aer_inward_selected_integer (q Q : nat) (M e : R) :
  0 <= e -> e*(1+Q%:R) <= 1/4 ->
  `|M-q%:R| <= e*(1+q%:R) -> `|M-Q%:R| <= 1/4 -> q = Q.
Proof.
move=> en small close test.
have qp := ler0n R Q.
have le : e <= 1/4.
  by apply: (le_trans _ small); rewrite mulrDr mulr1 lerDl mulr_ge0.
pose d : R := `|q%:R-Q%:R|.
have dn : 0 <= d := normr_ge0 _.
have near : q%:R <= Q%:R+d by rewrite addrC -lerBlDr; exact: ler_norm.
have part := ler_wpM2l en (lerD (lexx 1) near).
have gain := ler_wpM2r dn le.
have tri : d <= `|M-q%:R| + `|M-Q%:R|.
  have eqn : (q%:R:R)-Q%:R = (q%:R-M)+(M-Q%:R) by ring.
  by rewrite /d eqn [ `|M-q%:R|]distrC; exact: ler_normD.
have lt : d < 1 by rewrite [1+(_+_)]addrA [e*(_+d)]mulrDr in part; lra.
apply/eqP; rewrite eqn_leq.
have left (a b : nat) : `|(b%:R:R)-a%:R| < 1 -> (b <= a)%N.
  move=> low; rewrite leqNgt; apply/negP=> hi.
  have step : (a.+1%:R:R) <= b%:R by rewrite ler_nat.
  rewrite -addn1 natrD in step.
  have small0 := le_lt_trans (ler_norm _) low.
  lra.
have rev : `|(Q%:R:R)-q%:R| < 1 by rewrite distrC; exact lt.
by rewrite (left _ _ lt) (left _ _ rev).
Qed.
End InwardInteger.
