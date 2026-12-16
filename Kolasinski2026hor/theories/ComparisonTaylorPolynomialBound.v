(** Kolasiński, Lemma 10.16(a). Retain the Taylor polynomial of
    degree k and bound its error on the unit ball by the
    supremum norm of the differential of order k+1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearNorm
  NormHigherDifferentialUP NormHigherDifferentialUnique NormClassOneUP NormTaylorRemainderBound
  NormTaylorDiagonalBound NormJetUP NormJetSealed NormJet PolynomialFunctions PolynomialRepresentations.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonTaylorPolynomialBound.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variables (Z : nat -> lmodType R) (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y) (ZN : forall i, Z i -> R).
Arguments ZN i _ : clear implicits.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variables (A : set X) (f : X -> Y) (D : forall i, X -> Z i) (k : nat) (B : R).
Local Notation HD V g i y z := (has_norm_higher_differential NX ev ZN V g i y z).
Local Notation term i y w := ((((i`!)%:R)^-1) *: @ev i [ffun _ : 'I_i => y] w).

Theorem mk2_10_16_taylor_polynomial_unit_ball :
  0 <= B -> (forall y, NX y <= 1 -> A y /\ ZN k.+1 (D k.+1 y) <= B) ->
  (forall i, (i <= k.+1)%N -> forall y, A y -> HD A f i y (D i y)) ->
  norm_class_zero NX (ZN k.+1) A (D k.+1) ->
  exists P : PolynomialFunction X Y,
    (polynomial_degree P <= k)%N /\
    (forall i, (i <= k)%N -> HD setT P i 0 (D i 0)) /\
    forall y, NX y <= 1 -> NY (f y-P y) <= 3*B.
Proof.
move=> B0 on_ball regular continuous_top.
have zero_in : NX 0 <= 1 by rewrite (real_seminorm_zero hNX.1) ler01.
have at_zero : A 0 := (on_ball 0 zero_in).1.
have order_k := regular k (leqnSn k) 0 at_zero.
pose P := @NormJet.value R X Y NX NY hNX hNY Z ev ZN hZ A f k 0 (D k 0) order_k.
have jet := @NormJet.laws R X Y NX NY hNX hNY Z ev ZN hZ A f k 0 (D k 0) order_k.
have [coefficients [values expand]] := norm_jet_polynomial_expansion jet.
have polynomial y : P y = norm_taylor_value ev D 0 y k.
  rewrite expand subr0 /norm_taylor_value; apply: eq_bigr=> i _.
  have match_i := @norm_higher_differential_unique R X Y NX NY hNX hNY Z ev ZN hZ A f i 0 _ _
    (values i (ltn_ord i)) (regular i (ltnW (ltn_ord i)) 0 at_zero).
  by rewrite match_i.
exists P; split; first exact: norm_jet_polynomial_degree jet.
split.
- move=> i hi.
  exact: (norm_jet_differential_at_base hNX hNY hZ jet hi (regular i (leq_trans hi (leqnSn k)) 0 at_zero)).
move=> y Hy.
have lower y' : NX y' <= 1 -> NY (term k.+1 y (D k.+1 y')) <= B.
  move=> Hy'.
  have op := multilinear_operator_bound (continuous_multilinear_norm_laws (hZ k.+1) (D k.+1 y'))
    [ffun _ : 'I_k.+1 => y].
  have product : (\prod_(i < k.+1) NX ([ffun _ : 'I_k.+1 => y] i)) <= 1.
    under eq_bigr do rewrite ffunE.
    by rewrite prodr_const card_ord exprn_ile1 ?(real_seminorm_nonnegative hNX.1).
  have fac : 0 < (((k.+1)`!)%:R : R) by rewrite ltr0n fact_gt0.
  have inv0 : 0 <= (((k.+1)`!)%:R : R)^-1 by rewrite invr_ge0 ltW.
  have le_one : (((k.+1)`!)%:R : R)^-1 <= 1.
    by rewrite -[leRHS]invr1 (@lef_pV2 R _ _ fac ltr01) ler1n fact_gt0.
  rewrite (real_seminorm_scale hNY.1) (ger0_norm inv0).
  apply: le_trans (@ler_wpM2r R _ (real_seminorm_nonnegative hNY.1 _) _ _ le_one) _.
  rewrite mul1r; apply: le_trans op _.
  have norm0 := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm hNY (hZ k.+1)).1 (D k.+1 y').
  apply: le_trans (@ler_wpM2l R (ZN k.+1 (D k.+1 y')) norm0 _ _ product) _.
  rewrite mulr1; exact: (on_ball y' Hy').2.
have on_segment t (t01 : 0 <= t <= 1) : NX (0+t*:y) <= 1.
  have /andP[t0 t1] := t01.
  rewrite add0r (real_seminorm_scale hNX.1) (ger0_norm t0).
  by have h := ler_pM t0 (real_seminorm_nonnegative hNX.1 y) t1 Hy; rewrite mul1r in h.
have remainder := @norm_taylor_diagonal_remainder_bound R X Y NX NY hNX hNY Z ev ZN hZ
  A f D 0 y k B regular continuous_top (fun t hi => (on_ball _ (on_segment t hi)).1)
  (fun t hi => lower _ (on_segment t hi)).
rewrite add0r in remainder.
have split_T : norm_taylor_value ev D 0 y k.+1 = P y + term k.+1 y (D k.+1 0).
  by rewrite polynomial /norm_taylor_value big_ord_recr.
have regroup : f y-P y = (f y-norm_taylor_value ev D 0 y k.+1)+term k.+1 y (D k.+1 0).
  by rewrite split_T opprD addrA subrK.
rewrite regroup; apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
have centre := lower 0 zero_in.
have total := lerD remainder centre.
have same : 2*B+B = 3*B by ring.
by rewrite same in total.
Qed.

End ComparisonTaylorPolynomialBound.
