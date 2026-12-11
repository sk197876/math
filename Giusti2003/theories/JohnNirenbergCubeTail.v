(** Giusti (2003), Lemma 2.3, (2.31)–(2.37), pp. 59–61.
    Apply the stopping induction to the means of a vector field on
    cubes, with the seminorm defined by finite disjoint families. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses MeasureIntegralUP
  MeasureVectorIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP NonnegativeSum RealPower.
From Giusti2003 Require Import CalderonZygmundCellMeans JohnNirenbergScales
  JohnNirenbergChildThreshold JohnNirenbergInductionFactors JohnNirenbergStoppedLevels JohnNirenbergStoppedMass
  JohnNirenbergTailInduction JohnNirenbergWeakTail.
From Giusti2003 Require Import JohnNirenbergCubes JohnNirenbergMeanField
  JohnNirenbergPartitionBudget JohnNirenbergCellMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubeTail.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := (giusti_jn_cube root).
Local Notation S_eq := [the eqType of S].
Local Notation Q := (@giusti_jn_cube_domain R n root).
Local Notation m := (@giusti_jn_cube_mass R n root).
Variable W : lmodType R.
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation T := (real_norm_metric_space hN).
Variable u : E -> W.
Hypothesis hU : is_measure_summable Leb (real_total_integrand (fun x => N (u x))).
Variable y : S -> W.
Hypothesis hY : forall s, is_measure_vector_integral Leb
  (partial_function_total (giusti_jn_vector_cutoff (Q s) u : E -> T)) (y s).
Local Notation avg := (@giusti_jn_average R n root W y).
Local Notation v := (@giusti_jn_centered R n root W u y).
Local Notation g := (@giusti_jn_centered_length R n root W N u y).
Local Notation osc := (@giusti_jn_oscillation R n root W N u y).
Local Notation tail := (@giusti_jn_tail R n root W N u y).
Variables p q : R.
Hypotheses (hp : 0 < p) (hq : 1 < q) (hConj : p^-1+q^-1 = 1).
Local Notation tau := (giusti_jn_tau q n).
Local Notation retain := (giusti_jn_retained_fraction q n).

Definition giusti_jn_cube_cost s := m s * real_power (osc s / m s) p.
Local Notation cost := giusti_jn_cube_cost.
Local Notation P := (@giusti_jn_partition_budget R E S_eq Q cost).
Local Notation K s := (@giusti_jn_partition_seminorm R E S_eq Q cost p (Q s)).
Hypothesis hRoot : (P root < +oo)%E.

Lemma giusti_2_3_cube_singleton s : cost s <= real_power (K s) p.
Proof.
exact (@giusti_2_3_partition_seminorm_singleton R E S_eq Q cost root p hp hRoot
  (Q s) s (@giusti_jn_cube_within R n root s) (fun _ hx => hx)).
Qed.

Theorem giusti_2_3_cube_stopping s k sigma :
  0 < sigma -> osc s / m s <= sigma*tau k.+1 ->
  exists (D : set (nat*I)) (child : nat*I -> S),
    (forall i, D i -> osc (child i)/m (child i) <= (2:R)^+n.+1*sigma*tau k.+1) /\
    (nonnegative_sum D (fun i => (real_power (K (child i)) p)%:E) <=
      (real_power (K s) p)%:E)%E /\
    (nonnegative_sum D (fun i => (m (child i))%:E) <=
      (osc s/(sigma*tau k.+1))%:E)%E /\
    (tail s sigma <= nonnegative_sum D (fun i => tail (child i) (sigma*retain k)))%E.
Proof.
move=> hSig hSmall.
pose level := sigma*tau k.+1.
have hLevel : 0 < level by apply: mulr_gt0 hSig _; exact: giusti_jn_tau_positive.
have hG : is_measure_summable Leb (real_total_integrand (g s)) :=
  @giusti_2_3_centered_summable R n root W N hN hSep u hU y hY s.
have hNonneg x : 0 <= g s x := real_seminorm_nonnegative hN.1 (v s x).
have hMean : giusti_calderon_zygmund_mean Leb (g s) (Q s) <= level.
  by rewrite /giusti_calderon_zygmund_mean (giusti_jn_cube_measure s).2.
have [D [child [hD [hSub [hSize [hDisj hBelow]]]]]] :=
  @giusti_2_3_calderon_zygmund_children R n root s (g s) level hLevel hG hNonneg hMean.
pose cube i := Q (child i).
pose avgChild i := avg (child i) - avg s.
have hC i : D i -> N (avgChild i) <= giusti_calderon_zygmund_mean Leb (g s) (cube i) /\
    osc (child i) <= 2 * giusti_calderon_zygmund_integral Leb (g s) (cube i).
  move=> hi.
  exact: (@giusti_2_3_relative_child_oscillation R n root W N hN hSep u hU y hY s
    (child i) (hSub i hi)).
exists D, child; split.
- move=> i hi.
  have hm := giusti_jn_cube_mass_positive (child i).
  have hInv : 0 <= (m (child i))^-1 by rewrite invr_ge0 ltW.
  have hBound := @ler_wpM2r R _ hInv _ _ (hC i hi).2.
  apply: le_trans hBound _.
  have hUpper := (andP (hSize i hi)).2.
  rewrite /giusti_calderon_zygmund_mean (giusti_jn_cube_measure (child i)).2 in hUpper.
  rewrite -mulrA exprS /level -!mulrA.
  exact: (@ler_wpM2l R 2 ltac:(by rewrite ler0n) _ _ hUpper).
split.
- exact (@giusti_2_3_child_partition_seminorms R E S_eq Q cost root p hp hRoot
    [the choiceType of (nat*I)%type] cube D (Q s) (@giusti_jn_cube_within R n root s) hSub hDisj).
split.
- have hMul i : D i -> (level%:E * Leb (cube i) <=
      (giusti_calderon_zygmund_integral Leb (g s) (cube i))%:E)%E.
    move=> hi.
    have hLow := (andP (hSize i hi)).1.
    rewrite /giusti_calderon_zygmund_mean (giusti_jn_cube_measure (child i)).2 in hLow.
    rewrite (giusti_jn_cube_measure (child i)).2 -EFinM lee_fin.
    apply: ltW.
    by move: hLow; rewrite ltr_pdivlMr ?giusti_jn_cube_mass_positive.
  have hMass := @giusti_2_3_stopped_mass_bound R E [the choiceType of (nat*I)%type] Leb hLeb
    (Q s) cube D hD (giusti_jn_cube_measure s).1
    (fun i _ => (giusti_jn_cube_measure (child i)).1) hSub hDisj (g s) hG hNonneg
    level hLevel hMul.
  apply: le_trans _ hMass.
  apply: nonnegative_sum_mono=> i hi.
  by rewrite (giusti_jn_cube_measure (child i)).2.
pose delta := (2:R)^+n*level.
have hAvg i : D i -> N (avgChild i) <= delta.
  move=> hi; exact: le_trans (hC i hi).1 (andP (hSize i hi)).2.
have hOutside : measure_almost_everywhere Leb
    [set x | Q s x -> ~ (\bigcup_(i in D) cube i) x -> g s x <= sigma].
  apply: (measure_almost_everywhere_mono hLeb _ hBelow)=> x hx hX hNot.
  have hFrac := @giusti_2_3_retained_fraction_positive R q hq n k.
  have hTau := @giusti_jn_tau_positive R q hq n k.+1.
  have hPow : (1:R) <= (2:R)^+n by rewrite -(expr0 (2:R)) ler_eXn2l ?ltr1n.
  have hLe : tau k.+1 <= (2:R)^+n*tau k.+1.
    have h := @ler_wpM2r R (tau k.+1) (ltW hTau) _ _ hPow.
    by rewrite mul1r in h.
  have hLt : (2:R)^+n*tau k.+1 < 1 by rewrite -subr_gt0; exact: hFrac.
  apply: le_trans (hx hX hNot) _.
  have h := @ler_wpM2l R sigma (ltW hSig) _ _ (le_trans hLe (ltW hLt)).
  by rewrite mulr1 in h.
have hTail := @giusti_2_3_stopped_superlevel_cover R E [the choiceType of (nat*I)%type] W N hN
    Leb hLeb (Q s) cube D hD (v s) avgChild sigma delta hAvg hOutside.
apply: le_trans hTail _.
apply: nonnegative_sum_mono=> i hi.
rewrite /giusti_jn_tail /giusti_jn_child_level.
apply: (@measure_mono R E Leb hLeb)=> x [hx hLevelX]; split=> //.
have e : sigma - delta = sigma*retain k.
  rewrite /delta /level /giusti_jn_retained_fraction; ring.
rewrite /giusti_jn_centered_length -(@giusti_2_3_relative_child_center R n root W u y s (child i) (hSub i hi) x hx) -e.
exact: hLevelX.
Qed.
Local Notation lam := (giusti_jn_lambda q).
Local Notation A := (giusti_jn_product q n).
Local Notation beta k := ((q^-1)^+k).

Theorem giusti_2_3_cube_depth_bound k s sigma :
  0 < sigma -> osc s / m s <= sigma*tau k ->
  (tail s sigma <= (A k*real_power (lam k/sigma) (lam k)*
    (real_power (K s) (lam k-beta k)*real_power (osc s) (beta k)))%:E)%E.
Proof.
apply: (@giusti_2_3_iterated_tail_bound R [the choiceType of (nat*I)%type]
  S m osc (fun a => K a) tail
  (@giusti_jn_cube_mass_positive R n root)
  (@giusti_2_3_centered_nonnegative R n root W N hN hSep u hU y hY)
  (fun a => @giusti_2_3_partition_seminorm_nonnegative R E S_eq Q cost p (Q a))
  p q hp hq hConj n
  (@giusti_2_3_centered_tail_markov R n root W N hN hSep u hU y hY)
  giusti_2_3_cube_singleton _ k s sigma).
move=> a j t ht _ hj.
exact: (@giusti_2_3_cube_stopping a j t ht hj).
Qed.
End CubeTail.
