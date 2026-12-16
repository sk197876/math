(** OpenAI (2026), Lemma 7.1. Uniform tolerances for the induction on radii *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From OpenAI2026aer Require Import FitPairAnchor.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitThreshold.
Variables (R : realType) (D slope window phase height test origin beta alpha limit update : R).


(** Source for [aer_fit_tolerances]: blueprint ce:fit.
    The same constants govern the jet, the two physical
    tests and the height bound. The last three conditions
    are imposed also at all smaller relative heights. *)
Record aer_fit_tolerances (C M : R) : Prop := {
  aer_fit_tolerance_unit : M <= 1;
  aer_fit_tolerance_slope : slope <= C;
  aer_fit_tolerance_mass : 1+2*phase <= C;
  aer_fit_tolerance_height : height <= C;
  aer_fit_tolerance_test : test <= C;
  aer_fit_tolerance_tangent : slope*M <= 1;
  aer_fit_tolerance_window : window*M <= alpha/2;
  aer_fit_tolerance_overlap : window*M+(5*(slope*M)+3*(C*M)) <= alpha;
  aer_fit_tolerance_origin : (1+2*phase)*M <= origin/2;
  aer_fit_tolerance_density : forall b, 0 <= b <= M -> beta*b <= limit;
  aer_fit_tolerance_displacement : forall b, 0 <= b <= M -> beta*b*D <= 1;
  aer_fit_tolerance_update : forall b, 0 <= b <= M -> alpha/2+update*(beta*b) <= alpha
}.

(** Source for [aer_fit_choose_tolerances]: blueprint ce:fit.
    First take the physical comparison constant large.
    Then decrease the initial height once, independently
    of the point and the number of fitting steps. *)
Theorem aer_fit_choose_tolerances :
  0 < origin -> 0 < alpha -> 0 < limit ->
  exists C M0, [ /\ 0 < C, 0 < M0 &
    forall M, 0 < M <= M0 -> aer_fit_tolerances C M ].
Proof.
move=> op ap lp.
pose C := Num.max 1 (Num.max slope (Num.max (1+2*phase) (Num.max height test))).
have cp : 0 < C by rewrite /C lt_max ltr01.
have le : [ /\ slope <= C, 1+2*phase <= C, height <= C & test <= C ].
  by split; rewrite /C !le_max lexx ?orbT ?orbF.
have half : 0 < alpha/2 by rewrite divr_gt0.
have half0 : 0 < origin/2 by rewrite divr_gt0.
have small := @aer_fit_small_factor R.
have [r1 [p1 e1]] := small slope 1 ltr01.
have [r2 [p2 e2]] := small window _ half.
have [r3 [p3 e3]] := small (window+(5*slope+3*C)) _ ap.
have [r4 [p4 e4]] := small (1+2*phase) _ half0.
have [r5 [p5 e5]] := small beta _ lp.
have [r6 [p6 e6]] := small (beta*D) 1 ltr01.
have [r7 [p7 e7]] := small (update*beta) _ half.
pose r := Num.min (Num.min (Num.min 1 r1) (Num.min r2 r3))
  (Num.min (Num.min r4 r5) (Num.min r6 r7)).
have rp : 0 < r by rewrite /r !lt_min ltr01 p1 p2 p3 p4 p5 p6 p7.
exists C,r; split=> // M /andP[mp mr].
rewrite /r !le_min in mr.
move: mr=> /andP[/andP[/andP[u h1] /andP[h2 h3]] /andP[/andP[h4 h5] /andP[h6 h7]]].
have test0 x (hx : M <= x) : 0 <= M <= x by rewrite (ltW mp) hx.
have test1 x (hx : M <= x) b (hb : 0 <= b <= M) : 0 <= b <= x.
  have [lo hi] := andP hb; by rewrite lo (le_trans hi hx).
have [s1 s2 s3 s4] := le.
constructor=> //.
- exact (e1 M (test0 _ h1)).
- exact (e2 M (test0 _ h2)).
- by move: (e3 M (test0 _ h3)); rewrite !mulrDl -!mulrA.
- exact (e4 M (test0 _ h4)).
- by move=> b hb; exact (e5 b (test1 _ h5 _ hb)).
- move=> b hb; by rewrite mulrAC; exact (e6 b (test1 _ h6 _ hb)).
move=> b hb.
have pay := e7 b (test1 _ h7 _ hb).
rewrite -mulrA in pay; lra.
Qed.
End FitThreshold.
