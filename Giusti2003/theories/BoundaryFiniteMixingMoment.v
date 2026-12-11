(** Giusti (2003), section 10.3, the regular-boundary argument.
    Centre the pullback of a finite array by freezing the chart
    coefficients at the pole.  Keep the term with two extra
    powers of radius separate from the centred moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP TotalScalarLpLattice FiniteSumCauchy
  RealNormUP NormMetric RealPower FiniteMeasureBoundedNorm MeasureIntegralGraphEquivalence
  MeasurableTotalBasic MeasureAlmostUP.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import BoundaryRestrictedSquareMajorant.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_10_13_scalar_quadratic_shift (R : realType) (E : choiceType)
    (mu : set E -> \bar R) (hm : is_measure mu) (mass z : R) (f : E -> R) :
  0 <= mass -> mu setT=mass%:E -> total_scalar_lp mu (2:R)%:E f ->
  total_scalar_lp mu (2:R)%:E (fun x => f x-z).
Proof.
move=> hMass hM hf.
pose c := real_power `|z| 2.
have hc : 0 <= c := real_power_nonnegative _ _.
have hi := @finite_measure_constant_integral R E mu hm mass c hM.
have hi' : is_measure_integral mu (real_total_integrand (fun _ => c)) (c*mass)%:E.
  by apply: (measure_integral_graph_equivalent _ hi)=> x q; rewrite real_total_integrand_graph.
have hMeas := @measurable_total_constant R E (real_norm_metric_space (@scalar_absolute_value_norm R)) mu hm z.
have [hLp _] := @gt_scalar_lp_of_power R E mu hm 2 (fun _ => z) (c*mass)
  ltac:(by rewrite ler1n) (mulr_ge0 hc hMass) hMeas hi'.
exact: (@total_scalar_lp_subtract R E mu hm 2%E f _ hf hLp).
Qed.

Section BoundaryFiniteMixingMoment.
Variables (R : realType) (E : choiceType) (J : finType).
Variable mu : set E -> \bar R.
Hypothesis hmu : is_measure mu.
Variable U : set E.
Local Notation nu := (measure_restrict mu U).
Local Notation hm := (measure_restrict_is_measure hmu U).
Local Notation I g a := (is_measure_integral nu (real_total_integrand g) a%:E).
Variables (a f : J -> E -> R) (a0 f0 : J -> R).
Local Notation mix x := (\sum_j a j x*f j x).
Local Notation center := (\sum_j a0 j*f0 j).
Local Notation sq f1 := (fun x => \sum_j (f1 j x)^+2).

Theorem giusti_10_13_finite_chart_mixing_moment B eps b d :
  0 <= B -> 0 <= eps ->
  (forall j, `|a0 j| <= B) -> (forall j x, U x -> `|a j x-a0 j| <= eps) ->
  total_scalar_lp nu (2:R)%:E (fun x => mix x-center) ->
  I (sq (fun j x => f j x-f0 j)) b -> I (sq f) d ->
  exists q, I (fun x => (mix x-center)^+2) q /\ 0 <= q <= 2*#|J|%:R*(B^+2*b+eps^+2*d).
Proof.
move=> hB hE hA hVar hLp hb hd.
have hSum := @real_total_integral_add R E nu hm _ _ _ _
  (@real_total_integral_scale R E nu hm _ _ (B^+2) hb)
  (@real_total_integral_scale R E nu hm _ _ (eps^+2) hd).
have hI := @real_total_integral_scale R E nu hm _ _ (2*#|J|%:R) hSum.
apply: (@giusti_10_3_square_moment_from_majorant R E mu hmu U _ _ _ hLp hI)=> x hx.
pose c j := a0 j*(f j x-f0 j).
pose v j := (a j x-a0 j)*f j x.
have he : mix x-center=(\sum_j c j)+(\sum_j v j).
  rewrite -sumrN -!big_split /=.
  by apply: eq_bigr=> j _; rewrite /c /v; ring.
have h1 := @finite_sum_cauchy_squared R J predT c.
have h2 := @finite_sum_cauchy_squared R J predT v.
rewrite !cardT in h1 h2.
have hScalar (u z w : R) : 0 <= z -> `|u| <= z -> (u*w)^+2 <= z^+2*w^+2.
  move=> hz hU.
  have hU0 : u^+2 <= z^+2.
    by rewrite -[u^+2](ger0_norm (sqr_ge0 u)) normrX (ler_sqr (normr_ge0 _) hz).
  rewrite exprMn.
  exact: (@ler_wpM2r R (w^+2) (sqr_ge0 w) _ _ hU0).
have hC : (\sum_j (c j)^+2) <= \sum_j B^+2*(f j x-f0 j)^+2.
  apply: ler_sum=> j _.
  exact: hScalar (a0 j) B (f j x-f0 j) hB (hA j).
have hV : (\sum_j (v j)^+2) <= \sum_j eps^+2*(f j x)^+2.
  apply: ler_sum=> j _.
  exact: hScalar (a j x-a0 j) eps (f j x) hE (@hVar j x hx).
have hCV (v0 v1 : R) : (v0+v1)^+2 <= 2*(v0^+2+v1^+2).
  have he0 : 2*(v0^+2+v1^+2)-(v0+v1)^+2 = (v0-v1)^+2 by ring.
  by rewrite -subr_ge0 he0 sqr_ge0.
have h3 : (\sum_j c j)^+2+(\sum_j v j)^+2 <=
    #|J|%:R*((\sum_j (c j)^+2)+(\sum_j (v j)^+2)).
  rewrite mulrDr cardE.
  exact: lerD h1 h2.
have h4 : (\sum_j (c j)^+2)+(\sum_j (v j)^+2) <=
    B^+2*sq (fun j y => f j y-f0 j) x+eps^+2*sq f x.
  rewrite !mulr_sumr.
  exact: lerD hC hV.
have h5 := @ler_wpM2l R _ (ler0n R #|J|) _ _ h4.
have h6 := @ler_wpM2l R 2 (ler0n R 2) _ _ (le_trans h3 h5).
rewrite mulrA in h6.
rewrite he.
exact: le_trans (hCV _ _) h6.
Qed.
End BoundaryFiniteMixingMoment.
