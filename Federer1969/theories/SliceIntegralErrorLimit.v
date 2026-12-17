(** Federer (1969), 4.3.11, p. 448: geometrically small upper
    integrals of the errors in 4.3.2(2), pp. 438–439, give almost
    everywhere convergence of the integral flat slice distances. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureIndexedCover NonnegativeSum
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralBounds ZeroUpperIntegral
  PartialFunctionUP PartialFunctionBasic
  GeometricErrorBudget GeometricErrorTailSum GeometricUniformTail ExtendedRealReciprocalBounds
  ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [slice_upper_error_geometric_limit]: combine the
    upper-integral comparison of 2.4.3(2), p. 81, and 2.4.5, p. 84,
    with the countable covering rule of 2.1.2, p. 53. The geometric
    tail calculation is the one used in 3.2.16, p. 253. *)
Lemma slice_upper_error_geometric_limit (R : realType) (Y : choiceType)
    (mu : set Y -> \bar R) (hm : is_measure mu) (F : nat -> Y -> extended_real_line R)
    (C : R) (hC : (0 <= C)%R) :
  (forall j y, 0 <= F j y) ->
  (forall j, measure_upper_integral mu (partial_function_total (F j)) <=
    (C * geometric_error_budget (2:R) j)%R%:E) ->
  measure_almost_everywhere mu [set y | forall e : R, (0 < e)%R ->
    exists J, forall j, (J<=j)%N -> F j y <= e%:E].
Proof.
move=> hF hInt.
have hGood (e : R) : (0 < e)%R -> measure_almost_everywhere mu
    [set y | exists J, forall j, (J<=j)%N -> F j y <= e%:E].
  move=> he.
  pose c := (e^-1*C)%R.
  have hC0 : (0 <= c)%R by rewrite /c mulr_ge0 // invr_ge0; exact: ltW he.
  pose B j := [set y | e%:E < F j y].
  have hB j : mu (B j) <= (c*geometric_error_budget (2:R) j)%R%:E.
    have hMark := @nonnegative_upper_integral_superlevel_bound R Y mu hm (F j) e (hF j) he.
    have hInv : 0 <= (e^-1)%R%:E by rewrite lee_fin invr_ge0; exact: ltW he.
    have hLe := lee_wpmul2l hInv (le_trans hMark (hInt j)).
    by rewrite muleA -!EFinM mulVf ?gt_eqF // mul1e mulrA in hLe.
  pose D := \bigcap_J \bigcup_(j in [set j | (J<=j)%N]) B j.
  have hTail J : mu D <= (c*geometric_error_tail (2:R) J)%R%:E.
    have hSub : D `<=` \bigcup_(j in [set j | (J<=j)%N]) B j.
      by move=> y hy; exact: (hy J Logic.I).
    apply: le_trans (@measure_indexed_cover R Y nat mu hm D [set j | (J<=j)%N] B (countableP _) hSub) _.
    apply: le_trans _ (@geometric_error_weighted_tail_bound R J c hC0).
    by apply: nonnegative_sum_mono=> j _; exact: hB.
  have hNull : mu D = 0.
    apply/eqP; rewrite eq_le (measure_nonnegative hm _) andbT.
    apply: (@extended_real_reciprocal_upper_bound R (mu D) 0%R)=> q.
    pose d := ((q.+1%:R : R)^-1)%R.
    have hD : (0 < d)%R by rewrite /d invr_gt0 ltr0n.
    have hHalf : (0 < (2:R)^-1 < 1)%R.
      by rewrite invr_gt0 invf_lt1 ?ltr0n ?ltr1n.
    have [J hJ] := @geometric_uniform_tail R 2^-1 c d hHalf hC0 hD.
    rewrite add0r; apply: le_trans (hTail J) _.
    rewrite lee_fin /geometric_error_tail divff ?pnatr_eq0 // mul1r mulrC.
    exact: ltW (hJ J (leqnn J)).
  have hConull : measure_almost_everywhere mu (~` D) by rewrite /measure_almost_everywhere setCK.
  apply: (measure_almost_everywhere_mono hm _ hConull)=> y hy.
  apply: contrapT=> hNone; apply: hy=> J _.
  have [j [hj hBad]] : exists j, (J<=j)%N /\ B j y.
    apply: contrapT=> hContra; apply: hNone; exists J=> j hj.
    rewrite leNgt; apply/negP=> hBad; apply: hContra; by exists j.
  by exists j.
pose r (i : nat) := ((i.+1%:R : R)^-1)%R.
have hr i : (0 < r i)%R by rewrite /r invr_gt0 ltr0n.
have hAll := measure_almost_everywhere_countable hm (countableP [set: nat])
  (fun i (_ : True) => @hGood (r i) (hr i)).
apply: (measure_almost_everywhere_mono hm _ hAll)=> y hY e he.
have [i hi] := positive_reciprocal_nat_small he.
have [J hJ] := hY i Logic.I.
exists J=> j hj; apply: le_trans (hJ j hj) _.
by rewrite lee_fin; exact: ltW hi.
Qed.
