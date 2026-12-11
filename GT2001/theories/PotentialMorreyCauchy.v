(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    A sequence of classical approximants that is Cauchy in the
    function and gradient norms converges uniformly on the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions EuclideanBallVolume
  NormDifferentialUP NormClassOneUP AdmissibleDeformationRectifiableRestriction
  RealPower MeasureUP MeasureRestriction MeasureAlmostUP ConjugateExponents
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP TotalScalarLpLattice.
From GT2001 Require Import SobolevClassicalGradient.
From GT2001 Require Import PotentialMorreyDifference PotentialMorreyUniformLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyCauchy.
Variables (R : realType) (n : nat) (p r : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variable c : T.
Local Notation U := [set y : T | NX (y-c) < r].
Local Notation K := [set y : XT | NX (y-c) <= r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation m := (omega * r^+n).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Variable O : set X.
Variable hO : forall x, O x -> norm_domain_interior NX O x.
Variables (u : nat -> X -> R^o) (D : nat -> X -> Hom X R^o).
Local Notation d i j := (fun x : X => u i x-u j x).
Local Notation g i j := (fun y : T => NX (@gt_classical_gradient R n (D i) y - @gt_classical_gradient R n (D j) y)).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Theorem gt_7_26_ball_classical_approximants_uniform_limit :
  (0 < n)%N -> n%:R < p -> 0 < r -> K `<=` O ->
  (forall j, is_norm_class_one_field NX NS O (u j) (D j)) ->
  (forall j, L (u j)) -> (forall i j, L (g i j)) ->
  (forall e : R, 0 < e -> exists j, forall i k,
    (j <= i)%N -> (j <= k)%N -> N (d i k) < e /\ N (g i k) < e) ->
  exists h : X -> R^o, norm_class_zero NX NS U h /\
    forall e : R, 0 < e -> exists j, forall i, (j <= i)%N ->
      forall x, U x -> `|u i x-h x| < e.
Proof.
move=> hn hp hr hKO hD hU hG hSeq.
have hZero j : norm_class_zero NX NS U (u j).
  move=> x hx.
  have hxO : O x := hKO x (ltW hx).
  have [hIn hCont] := norm_class_one_zero (hD j) hxO.
  split.
  - exists (r-NX (x-c)); split; first by rewrite subr_gt0.
    move=> y hy.
    have h := inner_norm_triangle hX (x-c) y.
    have ex : x+y-c=x-c+y by rewrite addrAC.
    change (NX (x+y-c) < r).
    rewrite ex; lra.
  move=> e he; have [d0 [hd0 hE]] := hCont e he.
  exists d0; split=> // y hy hyD.
  exact: (hE y (hKO _ (ltW hy)) hyD).
apply: (@gt_7_26_uniform_cauchy_class_zero_limit R X NX U u hZero)=> e he.
pose a := real_power m q^-1/m.
pose b := (2*C*factor)*real_power r gamma.
pose v := `|a|+`|b|+1.
have hv : 0 < v by rewrite /v; apply: lt_le_trans ltr01 _; rewrite lerDr addr_ge0 ?normr_ge0.
have hStep : 0 < e/v by rewrite divr_gt0.
have [j hj] := hSeq _ hStep.
exists j=> i k hi hk x hx.
have [hf hGrad] := hj i k hi hk.
have h := @gt_7_26_local_class_one_ball_difference_bound R n p r c O hO
  (u i) (u k) (D i) (D k) hn hp hr hKO (hD i) (hD k) (hU i) (hU k) (hG i k) x hx.
have eA : (real_power m q^-1 * N (d i k))/m = a*N (d i k) by rewrite /a mulrAC.
rewrite eA -/b in h.
have hLpD := @total_scalar_lp_subtract R T mu hm p%:E _ _ (hU i) (hU k).
have hN0d := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E) hLpD.
have hN0g := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E) (hG i k).
have hda := le_trans (ler_wpM2r hN0d (ler_norm a)) (ler_wpM2l (normr_ge0 a) (ltW hf)).
have hgb := le_trans (ler_wpM2r hN0g (ler_norm b)) (ler_wpM2l (normr_ge0 b) (ltW hGrad)).
apply: le_lt_trans (le_trans h (lerD hda hgb)) _.
rewrite -mulrDl.
have hv' : (v*(e/v))=e by rewrite mulrCA mulfV ?mulr1 // gt_eqF.
have hScaled : (`|a|+`|b|)*(e/v)<v*(e/v).
  by rewrite (ltr_pM2r hStep) /v ltrDl.
by rewrite hv' in hScaled.
Qed.
End MorreyCauchy.
