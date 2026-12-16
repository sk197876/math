(** Menne (2013), Theorem 3.2, p. 722. Recover the actual
    quadratic moments of the gradient errors from the strong
    convergence of the Neumann iteration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP PartialFunctionBasic
  PartialNormedArithmetic PartialNormPower MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableNormedFunctionUP MeasurableNormedBasic MeasureLpNorm
  MeasureLpConvergence MeasureLpFiniteDifference MeasureLpDifferenceMembership
  MeasureLpMembershipUP MeasureLpCountableMeasurability MeasureLpPowerIntegral
  MeasureIntegralGraphEquivalence SummableRealFunctionUP MeasureIntegralUP
  RealPower RealPowerNaturalHausdorff ExtendedRealOrderLimit RealErrorOrderLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuadraticGradientLimit.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation T := (real_norm_metric_space hN).
Local Notation tot f := (partial_function_total (f : X -> T)).
Local Notation M f := (@is_measurable_normed_function R X H N hN mu f).
Local Notation lp := (measure_lp_norm mu N 2).
Local Notation dist := (measure_lp_distance mu N 2).
Local Notation Sq f := (fun x : X => (N (f x))^+2).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation hTwo := (ler1n R 2).

Local Lemma quadratic_partial_norm_integral f a :
  M f -> lp f=a%:E -> 0 <= a /\ is_measure_integral mu (partial_norm_power N 2 f) (a^+2)%:E.
Proof.
move=> hf he.
have h := @measure_lp_norm_nonnegative R X H N hN mu 2 f hm hTwo hf.1.
have ha : 0 <= a by move: h; rewrite he lee_fin.
split; first exact ha.
have hI := @measure_power_integral_from_finite_lp_norm R X H N hN mu hm 2 a f hTwo hf.1 he.
by rewrite (real_power_natural_exponent 2%N ha) in hI.
Qed.

Local Lemma total_norm_quadratic_integral (g : X -> H) a :
  M (tot g) -> lp (tot g)=a%:E -> Int (Sq g) (a^+2).
Proof.
move=> hg he.
have [_ hI] := quadratic_partial_norm_integral hg he.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hI)=> x y.
rewrite real_total_integrand_graph.
change ((exists z : T, g x=z /\ (real_power (N z) 2)%:E=y) <-> ((N (g x))^+2)%:E=y).
have e := real_power_natural_exponent 2%N (real_seminorm_nonnegative hN.1 (g x)).
split; first by move=> [z [<- h]]; rewrite -e.
by move=> h; exists (g x : T); split=> //; rewrite e.
Qed.

Theorem menne_3_2_quadratic_moments_of_gradient_limit (F : nat -> X -> H) (G : X -> H) :
  (forall j, M (tot (F j))) -> M (tot G) ->
  (forall j, (lp (tot (F j)) < +oo)%E) ->
  converges_in_lp_norm mu N 2 (fun j => tot (F j)) (tot G) ->
  (exists b, Int (Sq G) b) /\ exists a : nat -> R,
    (forall j, M (tot (fun x => F j x-G x)) /\ Int (Sq (fun x => F j x-G x)) (a j)) /\
    extended_order_limit (fun j => (a j)%:E) 0.
Proof.
move=> hF hG hFinite hConv.
have hInf := @lp_norm_limit_finite R X H N hN mu hm 2 _ _ hTwo hF hG hFinite hConv.
have fin_lp f : M f -> (lp f < +oo)%E -> is_measure_lp_function mu 2 f.
  move=> hf hF0.
  split; first exact hTwo.
  split; first exact hf.
  split; first exact hF0.
  exact: (@finite_lp_norm_countably_measurable R X H N hN mu hm 2 f hTwo hf.1 hF0).
have fn_fin f : M f -> (lp f < +oo)%E -> lp f \is a fin_num.
  move=> hf hfin; rewrite ge0_fin_numE //.
  exact: (@measure_lp_norm_nonnegative R X H N hN mu 2 f hm hTwo hf.1).
pose b := fine (lp (tot G)).
have eG : lp (tot G)=b%:E := esym (fineK (fn_fin _ hG hInf)).
split; first by exists (b^+2); exact: total_norm_quadratic_integral hG eG.
pose D j := partial_vector_subtract (tot (F j)) (tot G).
have hD j := @measure_lp_function_subtract R X H N hN mu hm 2 (tot (F j)) (tot G)
  (fin_lp _ (hF j) (hFinite j)) (fin_lp _ hG hInf).
pose u j := fine (lp (D j)).
have eD j : lp (D j)=(u j)%:E :=
  esym (fineK (fn_fin _ (hD j).2.1 (hD j).2.2.1)).
have hu j : 0 <= u j := (quadratic_partial_norm_integral (hD j).2.1 (eD j)).1.
exists (fun j => (u j)^+2); split; last first.
- apply: real_error_extended_order_limit=> epsilon he.
  have hE : 0 < Num.sqrt epsilon by rewrite sqrtr_gt0.
  have [J hJ] := hConv _ hE.
  exists J=> j hj.
  have h := hJ j hj.
  change (is_true ((lp (D j) < (Num.sqrt epsilon)%:E)%E)) in h.
  rewrite eD lte_fin in h.
  rewrite subr0 (ger0_norm (sqr_ge0 _)) -(sqr_sqrtr (ltW he)).
  by rewrite (@ltr_pXn2r R 2 _ _ _ (hu j) (sqrtr_ge0 _)) //; exact h.
move=> j.
pose V x := F j x-G x.
have he x y : partial_function_graph (D j) x y <-> V x=y.
  rewrite /D partial_vector_subtract_graph; split.
  - by move=> [a [y0 [ha [hb' ->]]]]; change (F j x=a) in ha; change (G x=y0) in hb'; rewrite /V ha hb'.
  by move=> <-; exists (F j x),(G x); split=> //; split.
have halmost : measure_almost_equal mu (D j) (tot V).
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
  by exists (V x : T); split; first apply/he.
split; first exact: (@measurable_normed_almost_equal R X H N hN mu hm _ _ (hD j).2.1 halmost).
have [hU hInt] := quadratic_partial_norm_integral (hD j).2.1 (eD j).
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hInt)=> x y.
rewrite real_total_integrand_graph.
change ((exists z : T, partial_function_graph (D j) x z /\ (real_power (N z) 2)%:E=y) <->
  ((N (V x))^+2)%:E=y).
have e := real_power_natural_exponent 2%N (real_seminorm_nonnegative hN.1 (V x)).
split.
- by move=> [z [/he <- hv]]; rewrite -e.
by move=> hy; exists (V x : T); split; [apply/he|rewrite e].
Qed.
End QuadraticGradientLimit.
