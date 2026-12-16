(** Menne (2013), Theorem 3.2, p. 722. The quadratic gradient
    estimates in the Neumann series give strong L2 convergence.
    The finite-p estimate passes to the limit by Fatou's lemma. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionLimitUP PartialFunctionExtensionUP
  PartialNormedArithmetic PartialNormPower MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureLpNorm MeasureLpCompleteness
  MeasureLpConvergence MeasureLpDistanceLaws MeasureLpAlmostTarget
  MeasureLpNormLowerLimit MeasureConvergenceUP MeasureConvergentSubsequence
  MeasurableNormedFunctionUP MeasurableNormedBasic MeasurableNormedDifference
  SummableRealFunctionUP RadialHolderExtensionPolar ExtendedPositivePower
  RealPower LatticeL1ApproximationLaws RealPowerNaturalHausdorff RealPowerHalfNatural RecurrentContraction
  ExtendedLowerLimit ExtendedLowerLimitUpperBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GeometricLpGradientLimit.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation tot f := (partial_function_total (f : X -> T)).
Local Notation M f := (is_measurable_normed_function mu f).
Local Notation Sq f := (fun x : X => (N (f x))^+2).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation lp p := (measure_lp_norm mu N p).
Local Notation d p := (measure_lp_distance mu N p).

Local Lemma quadratic_moment_nonnegative (f : X -> H) b :
  I (Sq f) b -> 0 <= b.
Proof.
move=> hb; have h := @total_integral_nonnegative R X mu (Sq f) b%:E hm
  (fun x => sqr_ge0 _) hb.
by move: h; rewrite lee_fin.
Qed.

Local Lemma quadratic_moment_distance (f g : X -> H) b :
  M (tot f) -> M (tot g) -> I (Sq (fun x => f x-g x)) b ->
  d 2 (tot f) (tot g) = (Num.sqrt b)%:E.
Proof.
move=> hf hg hb.
have hB := quadratic_moment_nonnegative hb.
have hfg := @measurable_normed_function_subtract R X H N hN mu hm (tot f) (tot g) hf hg.
have hI : is_measure_integral mu (partial_norm_power N 2
    (partial_vector_subtract (tot f) (tot g))) b%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hb)=> x z.
  rewrite real_total_integrand_graph.
  change (((N (f x-g x))^+2)%:E=z <->
    exists y : T, partial_function_graph (partial_vector_subtract (tot f) (tot g)) x y /\
      (real_power (N y) 2)%:E=z).
  have e y : real_power (N y) 2=(N y)^+2 :=
    @real_power_natural_exponent R (N y) 2 (real_seminorm_nonnegative hN.1 y).
  split.
  - move=> hz; exists (f x-g x : T); split; last by rewrite e.
    by apply/partial_vector_subtract_graph; exists (f x),(g x); split=> //; split.
  move=> [y [/partial_vector_subtract_graph [u [v [hu [hv hy]]]] hz]].
  change (f x=u) in hu; change (g x=v) in hv.
  by rewrite hu hv -hy -e.
rewrite /measure_lp_distance (@measure_lp_norm_of_integral R X H N hN mu 2 _ b%:E hm
    (ler1n R 2) hfg.1 hI) /extended_positive_power /=.
case: (ltgtP b 0) hB=> // [hB _|-> _].
- by rewrite -div1r real_power_positive_square_root.
by rewrite real_power_zero_base ?invr_eq0 ?pnatr_eq0 // sqrtr0.
Qed.

Theorem menne_3_2_geometric_gradient_limit (F : nat -> X -> H) (b : nat -> R) (rho p C : R) :
  is_complete_metric_space T ->
  0 < rho < 1 -> 1 <= p ->
  (forall j, M (tot (F j))) ->
  (forall j, I (Sq (fun x => F j.+1 x-F j x)) (b j)) ->
  (forall j, b j.+1 <= rho^+2*b j) ->
  (forall j, (lp p (tot (F j)) <= C%:E)%E) ->
  exists (G : X -> H) (s : nat -> nat),
    M (tot G) /\ converges_in_lp_norm mu N 2 (fun j => tot (F j)) (tot G) /\
    (forall j, (s j < s j.+1)%N) /\
    measure_almost_everywhere mu
      (partial_function_limit_locus (fun j => tot (F (s j))) (tot G)) /\
    (lp p (tot G) <= C%:E)%E.
Proof.
move=> hC hr hp hF hB hRec hCap.
have hr0 := (andP hr).1.
have hr1 := (andP hr).2.
have hb j : 0 <= b j := quadratic_moment_nonnegative (hB j).
have hGeo j : b j <= (rho^+j)^+2*b 0%N.
  elim: j=> [|j ih]; first by rewrite expr0 expr1n mul1r.
  apply: le_trans (hRec j) _.
  have e : (rho^+j.+1)^+2*b 0%N = rho^+2*((rho^+j)^+2*b 0%N).
    by rewrite [rho^+j.+1]exprS exprMn; ring.
  rewrite e.
  exact: (@ler_wpM2l R (rho^+2) (sqr_ge0 _) _ _ ih).
have hStep j : (d 2 (tot (F j.+1)) (tot (F j)) <=
    (rho^+j*Num.sqrt (b 0%N))%:E)%E.
  rewrite (quadratic_moment_distance (hF j.+1) (hF j) (hB j)) lee_fin.
  have h0 : 0 <= rho^+j*Num.sqrt (b 0%N) := mulr_ge0 (exprn_ge0 _ (ltW hr0)) (sqrtr_ge0 _).
  have hSq : (Num.sqrt (b j))^+2 <= (rho^+j*Num.sqrt (b 0%N))^+2.
    by rewrite exprMn !sqr_sqrtr ?hb //; exact: hGeo.
  by move: hSq; rewrite (@ler_pXn2r R 2 _ _ _ (sqrtr_ge0 _) h0).
pose tail j := rho^+j*Num.sqrt (b 0%N)/(1-rho).
have hDen : 0 < 1-rho by rewrite subr_gt0.
have hTail j : 0 <= tail j.
  exact: divr_ge0 (mulr_ge0 (exprn_ge0 _ (ltW hr0)) (sqrtr_ge0 _)) (ltW hDen).
have eTail j : tail j-tail j.+1 = rho^+j*Num.sqrt (b 0%N).
  rewrite /tail exprS.
  have e : rho^+j*Num.sqrt (b 0%N)-rho*rho^+j*Num.sqrt (b 0%N) =
      (rho^+j*Num.sqrt (b 0%N))*(1-rho) by ring.
  by rewrite -mulrBl e mulfK ?gt_eqF.
have hD j k : (j <= k)%N ->
    (d 2 (tot (F k)) (tot (F j)) <= (tail j-tail k)%:E)%E.
  move=> hjk.
  have hk l : (d 2 (tot (F (j+l)%N)) (tot (F j)) <= (tail j-tail (j+l)%N)%:E)%E.
    elim: l=> [|l ih].
    - rewrite addn0 subrr (quadratic_moment_distance (hF j) (hF j) (b:=0)) ?sqrtr0 //.
      have e : Sq (fun x => F j x-F j x) = (fun _=>0).
        by apply: funext=> x; rewrite subrr (real_seminorm_zero hN.1) expr0n.
      rewrite e; exact: real_total_zero_integral hm.
    rewrite addnS.
    apply: le_trans (@measure_lp_distance_triangle R X H N hN mu hm 2
      (tot (F (j+l)%N.+1)) (tot (F (j+l)%N)) (tot (F j)) (ler1n R 2) (hF _) (hF _) (hF _)) _.
    apply: le_trans (leeD (hStep (j+l)%N) ih) _.
    rewrite -EFinD lee_fin -eTail.
    have e : tail (j+l)%N-tail (j+l)%N.+1+(tail j-tail (j+l)%N) = tail j-tail (j+l)%N.+1.
      by ring.
    by rewrite e.
  by move: (hk (k-j)%N); rewrite subnKC.
have hTailSmall e : 0 < e -> exists K, forall j, (K <= j)%N -> tail j < e.
  move=> he.
  have h0 : 0 <= Num.sqrt (b 0%N)/(1-rho) := divr_ge0 (sqrtr_ge0 _) (ltW hDen).
  have [K hK] := geometric_contraction_small hr h0 he.
  exists K=> j hj.
  have hPow := ler_wiXn2l (ltW hr0) (ltW hr1) hj.
  rewrite /tail -mulrA.
  exact: le_lt_trans (ler_wpM2r h0 hPow) hK.
have hCauchy : cauchy_in_lp_norm mu N 2 (fun j => tot (F j)).
  move=> e he; have [K hK] := hTailSmall e he.
  exists K=> j k hj hk.
  have hOne i l : (i <= l)%N -> (K <= i)%N ->
      (d 2 (tot (F l)) (tot (F i)) < e%:E)%E.
    move=> hi hKi; apply: le_lt_trans (hD _ _ hi) _.
    rewrite lte_fin; apply: le_lt_trans _ (hK i hKi).
    by rewrite lerBlDr lerDl.
  case: (leqP j k)=> h.
  - rewrite (@measure_lp_distance_symmetric R X H N hN mu hm 2
      (tot (F j)) (tot (F k)) (ler1n R 2) (hF j) (hF k)).
    exact: hOne j k h hj.
  exact: hOne k j (ltnW h) hk.
have [v [s [hv [hs [hAe hLim]]]]] := @lp_norm_cauchy_complete R X H N hN hC mu hm 2
  (fun j => tot (F j)) (ler1n R 2) hF hCauchy.
have [G [hExt [hEq hG]]]:= @measurable_normed_total_representative R X H N hN mu hm v hv.
have hAeG : measure_almost_everywhere mu
    (partial_function_limit_locus (fun j => tot (F (s j))) (tot G)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAe)=> x [u [z [hu [hz hZ]]]].
  exists u,z; split=> //; split=> //.
  exact: hExt x z hz.
exists G,s; split; first exact hG.
split.
- exact: (@converges_in_lp_norm_almost_target R X H N hN mu hm 2 (ler1n R 2)
    _ v (tot G) hF hv hG hEq hLim).
split; first exact hs.
split; first exact hAeG.
apply: le_trans (@measure_lp_norm_lower_semicontinuous R X H N hN mu hm p
  (fun j => tot (F (s j))) (tot G) hp (fun j => (hF (s j)).1) hG.1 hAeG) _.
apply: extended_lower_limit_eventual_upper_bound (extended_lower_limit_laws _) _.
by exists 0%N=> j _; exact: hCap.
Qed.

(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Use the actual quadratic convergence to pass the interior gradient
    estimate to the limit along an almost-everywhere convergent subsequence. *)
Theorem menne_3_4_gradient_bound_from_quadratic_approximation
    (F : nat -> X -> H) (G : X -> H) (b : nat -> R) (p C : R) :
  is_complete_metric_space T ->
  1 <= p ->
  (forall j, M (tot (F j))) -> M (tot G) ->
  (forall j, I (Sq (fun x => F j x-G x)) (b j)) ->
  (forall e, 0 < e -> exists K, forall j, (K <= j)%N -> Num.sqrt (b j) < e) ->
  (forall e, 0 < e -> exists K, forall j, (K <= j)%N ->
    (lp p (tot (F j)) <= (C+e)%:E)%E) ->
  (lp p (tot G) <= C%:E)%E.
Proof.
move=> hC hp hF hG hb hCon hEst.
have hMu : converges_in_measure mu N (fun j => tot (F j)) (tot G).
  move=> e he.
  have he2 : 0 < real_power e ((2:R)/(2+1))^-1 := real_power_strictly_positive _ he.
  have [K hK] := hCon _ he2.
  exists K=> j hj.
  have hD := @measurable_normed_function_subtract R X H N hN mu hm
    (tot (F j)) (tot G) (hF j) hG.
  apply: (@lp_norm_small_gauge R X H N hN mu hm 2 e _ (ler1n R 2) he hD.1).
  by change (d 2 (tot (F j)) (tot G) < (real_power e ((2:R)/(2+1))^-1)%:E)%E;
    rewrite (quadratic_moment_distance (hF j) hG (hb j)) lte_fin; exact: hK.
have [s [hs hAe]] := @convergent_in_measure_almost_subsequence R X H N hN hC mu hm
  (fun j => tot (F j)) (tot G) hF hG hMu.
have hInd j : (j <= s j)%N.
  elim: j=> [|j ih]; first exact: leq0n.
  have hn : (j.+1 <= (s j).+1)%N := ih.
  exact: leq_trans hn (hs j).
have hFatou := @measure_lp_norm_lower_semicontinuous R X H N hN mu hm p
  (fun j => tot (F (s j))) (tot G) hp (fun j => (hF (s j)).1) hG.1 hAe.
have hB e : 0 < e -> (lp p (tot G) <= (C+e)%:E)%E.
  move=> he; apply: le_trans hFatou _.
  apply: extended_lower_limit_eventual_upper_bound (extended_lower_limit_laws _) _.
  have [K hK] := hEst e he.
  exists K=> j hj; exact: hK _ (leq_trans hj (hInd j)).
have hFin : lp p (tot G) \is a fin_num.
  rewrite ge0_fin_numE; last exact: (@measure_lp_norm_nonnegative R X H N hN mu p _ hm hp hG.1).
  exact: le_lt_trans (hB 1 ltr01) (ltry _).
have heq := fineK hFin.
rewrite -heq lee_fin.
apply/ler_addgt0Pr=> e he.
have h := hB e he.
by rewrite -heq lee_fin in h.
Qed.
End GeometricLpGradientLimit.
