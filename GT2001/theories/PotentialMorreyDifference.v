(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    Apply the classical ball estimate to the actual difference
    of two approximants and their classical differentials. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions EuclideanBallVolume
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialArithmetic NormDifferentialDirectional
  AdmissibleDeformationRectifiableRestriction RealPower
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic ConjugateExponents
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality TotalScalarLpLattice.
From GT2001 Require Import SobolevClassicalGradient.
From GT2001 Require Import PotentialMorreyBound PotentialMorreyLocal.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyDifference.
Variables (R : realType) (n : nat) (p r : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space GX).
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
Variables (u v : X -> R^o) (Du Dv : X -> Hom X R^o).
Local Notation d := (fun x : X => u x-v x).
Local Notation g := (fun y : T => NX (@gt_classical_gradient R n Du y - @gt_classical_gradient R n Dv y)).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Theorem gt_7_26_local_class_one_ball_difference_bound :
  (0 < n)%N -> n%:R < p -> 0 < r -> K `<=` O ->
  is_norm_class_one_field NX NS O u Du ->
  is_norm_class_one_field NX NS O v Dv ->
  L u -> L v -> L g ->
  forall x, U x ->
    `|u x-v x| <= (real_power m q^-1 * N d)/m
      + (2*C*factor)*real_power r gamma*N g.
Proof.
move=> hn hp hr hKO hu hv hUlp hVlp hG x hx.
have hU := (@norm_class_firstP R X R^o NX NS GX GS O u).2 (ex_intro _ Du hu).
have hV := (@norm_class_firstP R X R^o NX NS GX GS O v).2 (ex_intro _ Dv hv).
have hD := @norm_class_subtract R X R^o NX NS GX GS O u v 1%N hU hV.
have [Dd hDd] := (@norm_class_firstP R X R^o NX NS GX GS O d).1 hD.
have hEq y : O y -> Dd y = Du y-Dv y.
  move=> hy.
  have hf := @norm_class_one_differential R X R^o NX NS O u Du hu y hy.
  have hg := @norm_class_one_differential R X R^o NX NS O v Dv hv y hy.
  have hNeg := @norm_differential_scale R X R^o NX NS GX GS O v y (Dv y) (-1) hg.
  have hAdd := @norm_differential_add R X R^o NX NS GS O u _ y (Du y) _ hf hNeg.
  have he : (fun y => u y+(-1)*:v y) = d by apply: funext=> z; rewrite scaleN1r.
  rewrite he scaleN1r in hAdd.
  exact: (@norm_differential_unique R X R^o NX NS GX GS O d y _ _
    (@norm_class_one_differential R X R^o NX NS O d Dd hDd y hy) hAdd).
pose h y := NX (@gt_classical_gradient R n Dd y).
have hAo : measure_almost_everywhere mu [set y : T | h y = g y].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> y hy.
  have hyO : O y := hKO y (ltW hy).
  rewrite /h; congr (NX _).
  have e : Du y-Dv y = Du y+(-1)*:Dv y by rewrite scaleN1r.
  by apply/ffunP=> i; rewrite /gt_classical_gradient !ffunE (hEq y hyO)
    e hom_addE hom_scaleE scaleN1r.
have [hH _] := @gt_7_17_local_class_one_ball_oscillation R n p r c O hO d Dd hn hp hr hKO hDd.
have hN := @total_scalar_lp_norm_almost_equal R T mu hm p%:E h _ hH hG hAo.
have hDlp := @total_scalar_lp_subtract R T mu hm p%:E _ _ hUlp hVlp.
have hB := @gt_7_26_local_class_one_ball_value_bound R n p r c O hO d Dd
  hn hp hr hKO hDd hDlp x hx.
by rewrite /N /finite_total_scalar_lp_norm hN in hB.
Qed.
End MorreyDifference.
