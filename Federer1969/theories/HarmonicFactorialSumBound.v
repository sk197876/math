(** Federer (1969), 5.2.5, p. 539. The finite sum of
    reciprocal factorials is bounded by e in the estimate
    at the centre of the ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormClassOneUP NormClassOneLaws
  ScalarCoefficientLinearAlgebra ScalarTaylorWeights NormCurveTaylorIntegral NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialChain NormOpenDomainLaws
  StieltjesIntegral StieltjesSums StieltjesMonotone NormedStieltjesUP NormedStieltjesSums
  RealExponentialUP RealExponentialSealed RealExponentialDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [scalar_positive_taylor_integral]: supporting
    positivity of the remainder in the use of 3.1.11, p. 220,
    for the factorial sum in Federer 5.2.5, p. 539.
    Every tagged sum on the unit interval is nonnegative. *)
Lemma scalar_positive_taylor_integral (R : realType) (f : R -> R^o) (a : R) :
  (forall t, 0 <= t <= 1 -> 0 <= f t) ->
  has_normed_stieltjes_integral (fun t : R^o => `|t|) f (fun t => t) 0 1 a ->
  0 <= a.
Proof.
move=> hf [hab hL].
rewrite leNgt; apply/negP=> hN.
pose e := -a/2.
have he : 0 < e by rewrite /e divr_gt0 ?oppr_gt0 ?ltr0n.
have [d [hd hD]] := hL e he.
have [N hNmesh] := uniform_mesh_small hab hd.
pose w : seq R := uniform_partition 0 1 N.
have hw : is_tagged_partition 0 1 w := uniform_partition_is N hab.
have hMesh := uniform_partition_mesh (hNmesh N (leqnn N)).
have hClose := hD w hw hMesh.
rewrite normed_stieltjes_sum_scalar in hClose.
have hSum := @stieltjes_sum_lower_bound R (fun x => x)
  (fun x y h => h) f 0 0 1 w hw hf.
rewrite mul0r in hSum.
have hDiff : 0 <= stieltjes_sum f (fun t => t) w-a.
  rewrite subr_ge0; exact: le_trans (ltW hN) hSum.
rewrite (ger0_norm hDiff) /e in hClose.
lra.
Qed.

(** Source for [harmonic_exponential_taylor_lower]: the
    factor e in the centre estimate of Federer 5.2.5,
    p. 539, and the factorial-exponential bound on p. 540.
    Taylor's formula on the unit interval has a nonnegative
    integral remainder for t mapped to exp(a t), a >= 0. *)
Theorem harmonic_exponential_taylor_lower (R : realType) (n : nat) (a : R) :
  0 <= a -> (\sum_(i < n.+1) ((i`!)%:R : R)^-1*a^+i) <= @RealExponential.exponential R a.
Proof.
move=> ha.
pose e := @RealExponential.exponential R.
have he := @RealExponential.laws R.
pose A : R -> Prop := fun _ => True.
pose N := fun t : R^o => `|t|.
have hN := @scalar_absolute_value_norm R.
pose L := @scalar_coefficient_linear_map R R^o a.
have hBound : norm_bounded_linear N N L.
  exists a; split=> // t.
  change (`|t*a| <= a*`|t|).
  by rewrite normrM (ger0_norm ha) mulrC.
have hLin t : has_norm_differential N N A L t L.
  apply: (@norm_differential_linear R R^o R^o N N hN hN).
  - exact: norm_full_domain_interior.
  - exact: hBound.
pose D i (t : R) := (a^+i*e (L t) : R^o).
have hDomain : (fun t => A t /\ A (L t)) = A.
  by apply: funext=> t; apply: propext; split; [case|move=> _; split].
have hDer i t : has_norm_differential N N A (D i) t
    (@scalar_coefficient_linear_map R R^o (D i.+1 t)).
  have hChain := @norm_differential_chain R R^o R^o R^o N N N hN hN hN A A
    L e t L (@real_exponential_linear_term R (L t)) (hLin t) (@real_exponential_differential R (L t)).
  rewrite hDomain in hChain.
  have hScaled := @norm_differential_scale R R^o R^o N N hN hN A
    (fun z => e (L z)) t _ (a^+i) hChain.
  have hMap : a^+i *: hom_comp (@real_exponential_linear_term R (L t)) L =
      @scalar_coefficient_linear_map R R^o (D i.+1 t).
    apply: hom_ext=> x.
    rewrite hom_scaleE hom_compE.
    change (a^+i*(e (L t)*(x*a)) = x*(a^+i.+1*e (L t))).
    rewrite exprS; ring.
  by rewrite hMap in hScaled.
have hCont k : norm_class_zero N N A (D k).
  exact: (@norm_everywhere_differentiable_class_zero R R^o R^o N N hN
    A (D k) (fun t => scalar_coefficient_linear_map (D k.+1 t)) (fun t _ => hDer k t)).
have hTaylor := @norm_curve_taylor_integral R R^o N hN A D n
  (fun _ _ => Logic.I) (fun i _ t _ => hDer i t) (hCont n.+1).
have hPositive t : 0 <= t <= 1 -> 0 <= scalar_taylor_weight n t *: D n.+1 t.
  move=> /andP [_ ht].
  change (0 <= scalar_taylor_weight n t * D n.+1 t).
  apply: mulr_ge0.
  - rewrite /scalar_taylor_weight divr_ge0 ?ler0n //.
    by apply: exprn_ge0; rewrite subr_ge0.
  - rewrite /D mulr_ge0 ?exprn_ge0 //.
    exact: ltW (real_exponential_positive he (L t)).
have hRemainder := scalar_positive_taylor_integral hPositive hTaylor.
have hSum : (\sum_(i < n.+1) ((i`!)%:R)^-1 *: D i 0) =
    \sum_(i < n.+1) ((i`!)%:R : R)^-1*a^+i.
  apply: eq_bigr=> i _.
  change (((i`!)%:R : R)^-1 * (a^+i*e (0*a)) = ((i`!)%:R : R)^-1*a^+i).
  by rewrite /e mul0r (real_exponential_zero he) mulr1.
have hD1 : D 0%N 1 = e a.
  change (a^+0*e (1*a) = e a); by rewrite expr0 !mul1r.
by rewrite hD1 hSum subr_ge0 in hRemainder.
Qed.

(** Source for [harmonic_reciprocal_factorial_sum]: Federer
    5.2.5, p. 539, the factor e in the second inequality. *)
Theorem harmonic_reciprocal_factorial_sum (R : realType) (n : nat) :
  (\sum_(i < n.+1) ((i`!)%:R : R)^-1) <= @RealExponential.exponential R 1.
Proof.
have h := @harmonic_exponential_taylor_lower R n 1 ler01.
have hEq : (\sum_(i < n.+1) ((i`!)%:R : R)^-1*(1:R)^+i) =
    \sum_(i < n.+1) ((i`!)%:R : R)^-1.
  by apply: eq_bigr=> i _; rewrite expr1n mulr1.
by rewrite hEq in h.
Qed.
