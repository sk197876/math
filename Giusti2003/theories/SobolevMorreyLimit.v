(** Giusti (2003), section 3.3, Theorem 3.9(ii), equations
    (3.18)–(3.19). Apply both Morrey estimates of Theorem 3.8 to
    the approximants. Their uniform limit represents the original
    function by uniqueness of the limit in measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanBallVolume EllipticScalarGradient HilbertFormCompactness
  InnerNorm InnerMetric RealNormUP NormMetric Hom NormClassOneUP NormClassZeroTotalMeasurable
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureConvergenceUP MeasureGaugeComparison
  PartialFunctionUP PartialFunctionBasic PartialNormedArithmetic
  MeasurableNormedFunctionUP MeasureConvergenceLimitUniqueness SeparableTargetNormedMeasurability LocalUniquenessExample
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower RealErrorOrderLimit ExtendedRealOrderLimit.
From GT2001 Require Import SobolevClassicalGradient.
From Giusti2003 Require Import SobolevMorreyTheorem.
From Giusti2003 Require Import SobolevMorreyUniformLimit SobolevGradientLpDifference SobolevDerivativeDifference
  SobolevClassicalGradientLength SobolevLpNormContinuity SobolevStrongerLpLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyLimit.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NH := (inner_norm (@elliptic_scalar_gradient_productP R m)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation E := (inner_metric_space hX).
Local Notation grad := (@gt_classical_gradient R m).
Local Notation G := (@total_scalar_function R E).
Local Notation AE := (measure_almost_everywhere Leb).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (p d : R) (K : set E) (u : X -> R^o) (W : X -> X).
Hypotheses (hmp : m%:R < p) (hK : compact K) (hd : 0 <= d)
  (hDiam : forall x y, K x -> K y -> NX (x-y) <= d).
Variables (v : nat -> X -> R^o) (D : nat -> X -> H).
Hypotheses (hv : forall j, is_norm_class_one_field NX NS setT (v j) (D j))
  (hOff : forall j x, ~ K x -> v j x=0).
Local Notation L f := (total_scalar_lp Leb p%:E f).
Local Notation N f := (finite_total_scalar_lp_norm Leb p%:E f).
Local Notation err f g := (fun x : X => f x-g x).
Local Notation len F := (fun x : X => NX (F x)).
Local Notation ge F G := (fun x : X => NX (F x-G x)).
Local Notation lim f b := (extended_order_limit (fun i => (f i)%:E) b).
Local Notation gamma := (1-m%:R/p).
Local Notation C := ((2:R)^+m.+1*real_power omega (-p^-1)/gamma).

Theorem giusti_3_9_morrey_limit :
  L u -> L (len W) -> (forall j, L (v j) /\ L (ge (grad (D j)) W)) ->
  lim (fun j => N (err (v j) u)) 0 ->
  lim (fun j => N (ge (grad (D j)) W)) 0 ->
  exists w : X -> R^o, AE [set x : E | w x=u x] /\
    norm_class_zero NX NS setT w /\ (forall x, ~ K x -> w x=0) /\
    (forall x, `|w x| <= C*N (len W)*real_power d gamma) /\
    (forall x y, `|w x-w y| <= C*N (len W)*real_power (NX (x-y)) gamma).
Proof.
move=> hu hW hLp hUL hDL.
have hp : 1 < p by apply: le_lt_trans _ hmp; rewrite ler1n.
have hGa : 0 < gamma by rewrite subr_gt0 ltr_pdivrMr ?mul1r //; exact: lt_trans ltr01 hp.
pose g j := len (grad (D j)).
pose A := N (len W).
pose B := C*real_power d gamma.
have hC : 0 <= C := divr_ge0 (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (real_power_nonnegative _ _)) (ltW hGa).
have hB : 0 <= B := mulr_ge0 hC (real_power_nonnegative _ _).
have hLength P : (fun x : X => NH (P x)) = len (grad P).
  by apply: funext=> x; rewrite giusti_3_9_classical_gradient_length.
have hOne j := @giusti_3_8_morrey_compact_support R n p hmp (v j) (D j) (hv j) K hK (@hOff j).
have hBound j :
    L (g j) /\ (forall x y, `|v j x-v j y| <= (C*real_power (NX (x-y)) gamma)*N (g j)) /\
    (forall x, `|v j x| <= B*N (g j)).
  have h := hOne j.
  rewrite hLength in h.
  split; first exact: h.1.
  split=> [x y|x].
  - have e : (C*real_power (NX (x-y)) gamma)*N (g j) =
        C*N (g j)*real_power (NX (x-y)) gamma by ring.
    by rewrite e; exact: h.2.1.
  have e : B*N (g j)=C*N (g j)*real_power d gamma by rewrite /B; ring.
  by rewrite e; exact: (h.2.2 d hd hDiam x).
have hDiff i j : L (ge (grad (D i)) (grad (D j))) /\
    forall x, `|v i x-v j x| <= B*N (ge (grad (D i)) (grad (D j))).
  have h1 := @giusti_3_9_class_one_difference R X NX GX setT (v i) (v j) (D i) (D j) (hv i) (hv j).
  have off x : ~ K x -> err (v i) (v j) x=0 by move=> hx; rewrite !(@hOff _ x hx) subr0.
  have h := @giusti_3_8_morrey_compact_support R n p hmp (err (v i) (v j)) (err (D i) (D j)) h1 K hK off.
  have eL : (fun x : X => NH (D i x-D j x)) = ge (grad (D i)) (grad (D j)).
    apply: funext=> x.
    by rewrite -(@giusti_3_9_classical_gradient_subtract R m (D i) (D j) x)
      giusti_3_9_classical_gradient_length.
  rewrite eL in h.
  split; first exact: h.1.
  move=> x.
  have e : B*N (ge (grad (D i)) (grad (D j))) =
      C*N (ge (grad (D i)) (grad (D j)))*real_power d gamma by rewrite /B; ring.
  by rewrite e; exact: (h.2.2 d hd hDiam x).
have hCauchy eps : 0 < eps -> exists j, forall i k,
    (j <= i)%N -> (j <= k)%N -> forall x, `|v i x-v k x| < eps.
  move=> he.
  pose a := 1+B.
  have ha0 : 1 <= a.
    have h := lerD (lexx (1:R)) hB.
    by rewrite addr0 in h.
  have ha : 0 < a := lt_le_trans ltr01 ha0.
  pose t := eps/(a+a).
  have ht : 0 < t := divr_gt0 he (addr_gt0 ha ha).
  have [j hj] := hDL.2 t%:E ltac:(by rewrite lte_fin).
  exists j=> i k hi hk x.
  apply: le_lt_trans ((hDiff i k).2 x) _.
  have hPair := (@giusti_3_9_pairwise_gradient_error R E X NX GX Leb hm p
    (grad (D i)) (grad (D k)) W (hDiff i k).1.2.1 (hLp i).2 (hLp k).2).2.
  apply: le_lt_trans (@ler_wpM2l R B hB _ _ hPair) _.
  have hiB := hj i hi.
  have hkB := hj k hk.
  rewrite !lte_fin in hiB hkB.
  have h1 := ltrD hiB hkB.
  have hN0 : 0 <= N (ge (grad (D i)) W) + N (ge (grad (D k)) W).
    pose hN := @finite_total_scalar_lp_norm_laws R E Leb hm p%:E.
    exact: addr_ge0 (function_seminorm_nonnegative hN (hLp i).2)
      (function_seminorm_nonnegative hN (hLp k).2).
  have hBa : B <= a.
    have h := lerD (ltW (@ltr01 R)) (lexx B).
    by rewrite add0r in h.
  apply: le_lt_trans (@ler_wpM2r R _ hN0 _ _ hBa) _.
  have e : a*(t+t)=eps.
    have e1 : a*(t+t)=t*(a+a) by ring.
    have haA : 0 < a+a := addr_gt0 ha ha.
    by rewrite e1 /t divfK ?gt_eqF.
  by rewrite -e (ltr_pM2l ha).
have hAL : lim (fun i => N (g i)) A%:E.
  apply: (@real_integral_error_comparison_limit R _ (fun i => N (ge (grad (D i)) W)) _ _ hDL).
  move=> i; apply: le_trans (@giusti_3_9_lp_norm_difference R E Leb hm p _ _ (hBound i).1 hW) _.
  exact: (@giusti_3_9_gradient_length_error R E X NX GX Leb hm p _ _ (hBound i).1 hW (hLp i).2).
have [w [hUL' [hWC [hWO [hWB hWH]]]]] :=
  @giusti_3_9_uniform_holder_limit R X NX v K A (fun x y => C*real_power (NX (x-y)) gamma)
    (fun j => N (g j)) B (fun j => norm_class_one_zero (hv j)) hOff hCauchy hAL
    (fun j => (hBound j).2.2) (fun j => (hBound j).2.1).
have hWM := @norm_class_zero_total_measurable R X R^o NX NS GX GS Leb hm
  (@euclidean_distribution_measure_open R m) w hWC.
have hWL : converges_in_measure Leb NS (fun j => G (v j)) (G w).
  move=> eps he.
  have he2 : 0 < eps/2 by rewrite divr_gt0 ?ltr0n.
  have [j hj] := hUL' _ he2.
  exists j=> i hi.
  have hBound0 x z : partial_function_graph (partial_vector_subtract (G (v i)) (G w)) x z ->
      `|z| <= eps/2.
    move=> hz.
    have [a [b [ha [hb eZ]]]] := (partial_vector_subtract_graph _ _ _ _).1 hz.
    change (v i x=a) in ha; change (w x=b) in hb.
    by rewrite eZ -ha -hb; exact: ltW (hj i hi x).
  apply: le_lt_trans (@measure_gauge_uniform_norm_bound R E R^o Leb hm NS _ _ (ltW he2) hBound0) _.
  rewrite lte_fin.
  have h2 := ltr_leD he2 (lexx (eps/2)).
  by rewrite add0r -splitr in h2.
have huL := @giusti_3_9_lp_limit_in_measure R E Leb hm p v u (ltW hp) (fun j => (hLp j).1) hu hUL.
have hML j := ((@total_scalar_lp_finite_equivalence R E Leb hm p (v j)).1 (hLp j).1).2.1.
have hMU := ((@total_scalar_lp_finite_equivalence R E Leb hm p u).1 hu).2.1.
have hMW : is_measurable_normed_function Leb (G w).
  have [S [hS hD0]] := @scalar_norm_separable R.
  exact: (@separable_target_measurable_normed R E R^o NS GS S Leb hm _ hS hD0 hWM).
have hAe := @convergent_in_measure_limits_almost_equal R E R^o NS GS Leb hm
  (fun j => G (v j)) (G w) (G u) hML hMW hMU hWL huL.
exists w; split.
- apply: (@measure_almost_everywhere_mono R E Leb hm _ _ _ hAe)=> x [a [ha hb]].
  by transitivity a.
split=> //; split=> //; split.
- move=> x; have e : C*A*real_power d gamma=B*A by rewrite /B; ring.
  by rewrite e; exact: hWB.
move=> x y.
have e : C*A*real_power (NX (x-y)) gamma=(C*real_power (NX (x-y)) gamma)*A by ring.
by rewrite e; exact: hWH.
Qed.
End SobolevMorreyLimit.
