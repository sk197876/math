(** Federer (1959), supporting 4.8(6). For a real one-Lipschitz
    function with unit gradient on a Euclidean ball, the maximal
    increment equals the radius. Use compact maxima and the
    first-order remainder to obtain the endpoint of the ascent. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric RealNormUP HilbertFormCompactness
  NormDifferentialUP MetricClosedBalls EuclideanClosedBallCompact CompactMaximum
  NormMetricScaleContinuity NormMetricContinuity RealMetricBackground.
From Federer1959 Require Import NearestDistanceSquareDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnitGradientBallAscent.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation cov := (@federer1959_distance_gradient_covector R n).

Lemma federer1959_unit_gradient_ball_ascent (G : set E) (f : E -> R) (g : E -> X) (x : E) (r : R) :
  0<r -> metric_closed_ball x r `<=` G ->
  (forall y z, `|f y-f z|<=N (y-z)) ->
  (forall y, G y -> N (g y) = 1 /\
    has_norm_differential N (fun t : R^o=>`|t|) G f y (cov (g y))) ->
  exists z, metric_closed_ball x r z /\ f z=f x+r.
Proof.
move=> hr hG hf hg.
pose K := metric_closed_ball x r.
have hK : compact K := @euclidean_closed_metric_ball_compact R n x r.
have hx : K x.
  by change (N (x-x)<=r); rewrite subrr inner_norm0; exact: ltW.
have hn : K !=set0 by exists x.
have cf : continuous (fun z : E=>(f z : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E (real_line_metric R) _ 1 ler01)=> y z.
  by rewrite real_line_metric_distanceE mul1r.
have [z [hz hTop]] := @continuous_compact_maximum R E K (fun z=>(f z : R^o)) hn hK cf.
exists z; split=> //.
have hb w (hw : K w) : N (w-x)<=r.
  change (is_true (N (x-w)<=r)) in hw.
  by rewrite (real_seminorm_subtract NX.1).
have hUpper : f z-f x<=r :=
  le_trans (ler_norm _) (le_trans (hf z x) (hb z hz)).
have hLower : 0<=f z-f x by rewrite subr_ge0; exact: hTop.
have hEq : f z-f x=r.
  apply/eqP; rewrite eq_le hUpper /=; apply: contraT; rewrite -ltNge=> hLess.
  pose c := ((f z-f x)/r+1)/2.
  have hc : 0<c.
    have hRatio := divr_ge0 hLower (ltW hr).
    rewrite /c divr_gt0 ?ltr0n //; lra.
  have hcr : (f z-f x)/r<1 by rewrite ltr_pdivrMr // mul1r.
  have hC : c<1 by rewrite /c; lra.
  have hCS : f z-f x<c*r.
    rewrite -ltr_pdivrMr // /c; lra.
  pose F w := f w-c*N (w-x).
  have hDist w u : `|N (w-x)-N (u-x)|<=N (w-u).
    have he : (w-x)-(u-x)=w-u by rewrite opprB addrA subrK.
    have hbnd := @real_norm_change_bound R X N NX (w-x) (u-x).
    by rewrite he in hbnd.
  have hCont : continuous (fun w : E=>(F w : real_line_metric R)).
    apply: (@metric_fixed_lipschitz_continuous R E (real_line_metric R) _ (1+c) _).
      exact: addr_ge0 ler01 (ltW hc).
    move=> w u; rewrite real_line_metric_distanceE /F.
    have -> : f w-c*N (w-x)-(f u-c*N (u-x))=(f w-f u)-c*(N (w-x)-N (u-x)) by ring.
    have hTri := ler_normD (f w-f u) (- (c*(N (w-x)-N (u-x)))).
    apply: le_trans hTri _.
    rewrite normrN normrM (ger0_norm (ltW hc)) mulrDl mul1r.
    exact: lerD (hf w u) (ler_wpM2l (ltW hc) (hDist w u)).
  have [p [hp hMax]] := @continuous_compact_maximum R E K (fun w=>(F w : R^o)) hn hK hCont.
  have hpR : N (p-x)=r.
    apply/eqP; rewrite eq_le (hb p hp) /=; apply: contraT; rewrite -ltNge=> hInner.
    have [hUnit hDp] := hg p (hG _ hp).
    pose e := (1-c)/2.
    have he : 0<e by rewrite /e divr_gt0 ?ltr0n ?subr_gt0.
    have [d [hd hRem]] := norm_differential_remainder hDp he.
    pose s := Num.min d (r-N (p-x))/2.
    have hMargin : 0<Num.min d (r-N (p-x)) by rewrite lt_min hd subr_gt0.
    have hs : 0<s by rewrite /s divr_gt0 ?ltr0n.
    have hs0 : s<Num.min d (r-N (p-x)).
      rewrite /s ltr_pdivrMr ?ltr0n //.
      lra.
    move: hs0; rewrite lt_min=> /andP [hsD hsK].
    pose v := s*:g p.
    have hV : N v=s by rewrite /v (real_seminorm_scale NX.1) hUnit mulr1 (ger0_norm (ltW hs)).
    have hIn : K (p+v).
      change (N (x-(p+v))<=r).
      rewrite (real_seminorm_subtract NX.1).
      have -> : p+v-x=(p-x)+v by rewrite addrAC.
      have hB := inner_norm_triangle hP (p-x) v.
      rewrite hV in hB; lra.
    have hInc := hRem v (hG _ hIn) (ltac:(by rewrite hV)).
    have hEval : cov (g p) v=s.
      have hQ : P (g p) (g p) = 1.
        by rewrite -(inner_norm_sqr hP (g p)) hUnit expr1n.
      rewrite /v federer1959_distance_gradient_covectorE (bilZr (inner_bilinear hP)) hQ.
      by change (s*1=s); rewrite mulr1.
    rewrite hV hEval ler_norml in hInc.
    move/andP: hInc=> [hIncrease _].
    have hPenalty := le_trans (ler_norm _) (hDist (p+v) p).
    have hev : p+v-p=v by rewrite [p+v]addrC addrK.
    rewrite hev hV in hPenalty.
    have hP := hMax _ hIn.
    rewrite /F in hP.
    have heq : e=(1-c)/2 by [].
    nra.
  have hStart := hMax _ hx.
  rewrite /F subrr inner_norm0 mulr0 subr0 hpR in hStart.
  have hEnd := hTop _ hp.
  lra.
lra.
Qed.
End UnitGradientBallAscent.
