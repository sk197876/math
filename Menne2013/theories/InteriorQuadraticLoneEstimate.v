(** Menne (2013), proof of Theorem 3.4, p. 724. Convert
    an interior quadratic pointwise estimate into an L1
    pointwise estimate by maximising over a smaller closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  MetricClosedBalls CoveringFamilyUP MetricPairDistance TopologicalProductMaps SubmanifoldCompactChartExistence CompactRelativeMaximum.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorQuadraticLoneEstimate.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Variable a : T.
Variables r C J : R.
Hypotheses (hr : 0 < r) (hC : 0 <= C) (hJ : 0 <= J).
Variable F : T -> R^o.
Local Notation B := (metric_open_ball a r).
Local Notation q := (r/4).
Local Notation K := (metric_closed_ball a (3*q)).

Theorem menne_3_4_lone_pointwise_from_quadratic :
  (forall x, B x -> {for x, continuous F}) ->
  (forall x, B x -> 0 <= F x) ->
  (forall (x : T) s M, 0 < s -> metric_closed_ball x s `<=` B ->
    (forall y, metric_open_ball x s y -> F y <= M) ->
    (F x)^+2 <= C * (s^+m)^-1 * M * J) ->
  forall y, metric_closed_ball a (r/2) y ->
    F y <= C * (16/r)^+m * J.
Proof.
move=> hCont hNonnegative hQuadratic y hy.
pose gap x := 3*q-mdist a x.
pose weight x := (gap x)^+m*F x.
have hQ : 0 < q := divr_gt0 hr (ltr0n R 4).
have eRadii : 4*q = r by rewrite mulrCA mulfV ?pnatr_eq0 // mulr1.
have eHalf : r/2 = 2*q.
  have e4 : (4:R) = 2*2 by ring.
  by rewrite -{1}eRadii mulrAC e4 -[2*2*2^-1]mulrA mulfV ?pnatr_eq0 // mulr1.
have hKr : 3*q < r by rewrite -eRadii; lra.
have hK0 : 0 <= 3*q by lra.
have hKB : K `<=` B by move=> x hx; exact: le_lt_trans hx hKr.
have hKy : K y.
  move: hy; rewrite /metric_closed_ball /= eHalf=> hy'.
  change (mdist a y <= 3*q); lra.
have hPair : continuous (fun p : T => (a,p)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> p.
have hD : continuous (fun p : T => (mdist a p : R^o)).
  move=> p; exact: continuous_comp (hPair p) (@metric_pair_distance_continuous R T (a,p)).
have hGapCont : continuous (fun p : T => (gap p : R^o)).
  move=> p; apply: (@continuousB R R^o T (fun _ => 3*q) (fun z => mdist a z) p).
  - exact: cst_continuous.
  exact: hD.
have hPower k : continuous (fun p : T => ((gap p)^+k : R^o)).
  elim: k=> [|k ih] p.
  - have e : (fun z : T => ((gap z)^+0 : R^o)) = (fun _ : T => (1 : R^o)) by apply: funext=> z; rewrite expr0.
    by rewrite e; exact: cst_continuous.
  have e : (fun z : T => ((gap z)^+k.+1 : R^o)) = (fun z : T => (gap z*(gap z)^+k : R^o)).
    by apply: funext=> z; rewrite exprS.
  by rewrite e; exact: continuousM (hGapCont p) (ih p).
have hW : {within K, continuous weight}.
  apply: continuous_in_subspaceT=> x /asboolP hx.
  exact: continuousM (hPower m x) (hCont x (hKB x hx)).
have hKne : K !=set0.
  exists a; change (mdist a a <= 3*q).
  by rewrite mdistxx.
have [x [hx hMax]] := @continuous_compact_relative_maximum R T K weight
  hKne (@euclidean_inner_closed_ball_compact R m a (3*q)) hW.
have hxB := hKB x hx.
have hF := hNonnegative x hxB.
have hgY : q <= gap y.
  change (is_true (mdist a y <= r/2)) in hy; rewrite eHalf in hy.
  by rewrite /gap; lra.
have hgYp : 0 < gap y := lt_le_trans hQ hgY.
have hPowY : 0 < (gap y)^+m := exprn_gt0 _ hgYp.
have hGoal0 : 0 <= C*(16/r)^+m*J.
  by apply: mulr_ge0 hJ; rewrite mulr_ge0 // exprn_ge0 ?divr_ge0 // ltW.
case: (eqVneq (F y) 0)=> [->|hy0]; first exact hGoal0.
have hY : 0 < F y by rewrite lt_neqAle eq_sym hy0 hNonnegative //; exact: hKB.
have hPos : 0 < weight x := lt_le_trans (mulr_gt0 hPowY hY) (hMax y hKy).
have hG : 0 < gap x.
  have hg0 : 0 <= gap x by rewrite /gap subr_ge0; exact hx.
  rewrite lt_neqAle eq_sym hg0 andbT.
  apply/eqP=> he.
  by move: hPos; rewrite /weight he expr0n // mul0r ltxx.
have hFx : 0 < F x.
  rewrite lt_neqAle hF andbT.
  apply/eqP=> he.
  by move: hPos; rewrite /weight -he mulr0 ltxx.
pose s := gap x/2.
have hs : 0 < s by rewrite /s divr_gt0 // ltr0n.
have hGap z : metric_closed_ball x s z -> s <= gap z.
  move=> hz.
  have h := le_trans (metric_triangle a x z) (lerD (lexx (mdist a x)) hz).
  change (is_true (mdist a z <= mdist a x + s)) in h.
  have eS : 2*s=gap x by rewrite /s mulrCA mulfV ?pnatr_eq0 // mulr1.
  rewrite /gap in eS *; lra.
have hIn z : metric_closed_ball x s z -> K z.
  move=> hz; have h := le_trans (ltW hs) (hGap z hz).
  by move: h; rewrite /gap subr_ge0.
have hM z : metric_open_ball x s z -> F z <= (2:R)^+m*F x.
  move=> hz; have hc : metric_closed_ball x s z := ltW hz.
  have h := hMax z (hIn z hc).
  have hZ := hNonnegative z (hKB z (hIn z hc)).
  have hI := lerXn2r m (ltW hs) (le_trans (ltW hs) (hGap z hc)) (hGap z hc).
  have hS := le_trans (ler_wpM2r hZ hI) h.
  rewrite /weight /s exprMn exprVn in hS.
  have hDiv : 0 < (2:R)^+m := exprn_gt0 _ (ltr0n R 2).
  have hGpow : 0 < (gap x)^+m := exprn_gt0 _ hG.
  have hS2 : (gap x)^+m * ((2:R)^+m)^-1 * F z <= (gap x)^+m*F x := hS.
  rewrite -mulrA (ler_pM2l hGpow) in hS2.
  by move: hS2; rewrite [((2:R)^+m)^-1*_]mulrC (ler_pdivrMr _ _ hDiv) [F x*_]mulrC.
have hBound := hQuadratic x s _ hs (subset_trans hIn hKB) hM.
have eR : C * (s^+m)^-1 * ((2:R)^+m * F x) * J =
    F x * (C * ((2:R)^+m / s^+m) * J) by ring.
rewrite eR expr2 (ler_pM2l hFx) in hBound.
have ePow : ((2:R)^+m / s^+m) = ((4:R)^+m / (gap x)^+m).
  rewrite -!exprVn -!exprMn /s invfM invrK.
  congr (_ ^+ m); ring.
rewrite ePow in hBound.
have h0 := ler_wpM2l (ltW (exprn_gt0 m hG)) hBound.
have cancel_radius (d : R) : 0 < d -> d * (C*(4^+m/d)*J) = C*4^+m*J.
  move=> hd.
  have e : d * (C*(4^+m/d)*J) = (d*d^-1)*(C*4^+m*J) by ring.
  by rewrite e mulfV ?gt_eqF // mul1r.
rewrite cancel_radius ?exprn_gt0 // in h0.
have hY0 := hNonnegative y (hKB y hKy).
have hYscale := ler_wpM2r hY0 (lerXn2r m (ltW hQ) (ltW hgYp) hgY).
have hYbound := le_trans hYscale (le_trans (hMax y hKy) h0).
have hRP : 0 < q^+m := exprn_gt0 _ hQ.
have eRatio : 4^+m/q^+m = (16/r)^+m.
  rewrite -!exprVn -!exprMn invfM invrK.
  congr (_ ^+ m); ring.
rewrite -eRatio -(ler_pM2l hRP) cancel_radius //.
Qed.
End InteriorQuadraticLoneEstimate.
