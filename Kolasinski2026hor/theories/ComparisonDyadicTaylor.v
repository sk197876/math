(** Kolasiński, Lemma 10.13(1). Taylor's formula and the limits
    of the centre jets give the uniform comparison with the limiting
    polynomial on the selected dyadic scale. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormHigherDifferentialUP
  NormRegularity NormClassOneUP NormTaylorRemainderBound NormTaylorDiagonalBound ContinuousMultilinearUP ContinuousMultilinearNorm.
From MK2 Require Import ComparisonDyadicRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicTaylor.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variables (Z : nat -> lmodType R) (ev : forall j, {ffun 'I_j -> X} -> Hom (Z j) Y) (ZN : forall j, Z j -> R).
Hypothesis hZ : forall j, is_continuous_multilinear_space NX NY (@ev j) (@ZN j).
Variables (k : nat) (r M B : R) (A : nat -> set X) (v : nat -> X -> Y).
Variable D : nat -> forall j, X -> Z j.
Variable J : forall j, Z j.
Local Notation s i := (((2:R)^-1)^+i*r).
Local Notation polynomial := (norm_taylor_value ev (fun j (_ : X) => J j) 0).
Local Notation term j x F := (((j`!)%:R)^-1 *: @ev j [ffun _ : 'I_j => x] F).

Local Lemma taylor_diagonal_bound j x (F : Z j) :
  NY (term j x F) <= (@ZN j F)*(NX x)^+j.
Proof.
have size := multilinear_operator_bound (continuous_multilinear_norm_laws (@hZ j) F) [ffun _ : 'I_j => x].
have product : \prod_(a < j) NX ([ffun _ : 'I_j => x] a) = (NX x)^+j.
  under eq_bigr do rewrite ffunE.
  by rewrite prodr_const card_ord.
rewrite product in size.
have fac : 0 < ((j`!)%:R : R) by rewrite ltr0n fact_gt0.
have one : (1:R) <= (j`!)%:R by rewrite ler1n fact_gt0.
have q0 : 0 <= ((j`!)%:R : R)^-1 by rewrite invr_ge0 ltW.
have q1 : ((j`!)%:R : R)^-1 <= 1.
  by rewrite -[leRHS]invr1 (@lef_pV2 R _ _ fac ltr01).
rewrite (real_seminorm_scale hNY.1) (ger0_norm q0).
have nonnegative := real_seminorm_nonnegative hNY.1 (@ev j [ffun _ : 'I_j => x] F).
have scaled := ler_wpM2r nonnegative q1.
rewrite mul1r in scaled.
exact: (le_trans scaled size).
Qed.

Theorem mk2_10_13_comparison_dyadic_taylor :
  0 < r <= 1 -> 0 <= M -> 0 <= B ->
  (forall i j, (j <= k.+1)%N -> forall x, A i x ->
    has_norm_higher_differential NX ev ZN (A i) (v i) j x (D i j x)) ->
  (forall i, norm_class_zero NX (@ZN k.+1) (A i) (D i k.+1)) ->
  (forall i x, NX x <= s i/4 -> A i x /\ @ZN k.+1 (D i k.+1 x) <= B) ->
  (forall i j, (j <= k)%N -> @ZN j (D i j 0-J j) <= 2*M*(s i)^+(k.+2-j)) ->
  forall rho, 0 < rho -> rho <= r/4 -> exists i,
    s i/8 < rho <= s i/4 /\ forall x, NX x <= rho ->
    NY (v i x-polynomial x k) <= ((3*B+2*M*k.+1%:R)*8^+k.+1)*rho^+k.+1.
Proof.
move=> /andP[r0 r1] M0 B0 regular continuous_top high_diff jets rho rho0 ranges.
have [i /andP[lower upper]] := @mk2_10_13_comparison_dyadic_scale_choice R r rho r0 rho0 ranges.
exists i; split; first by rewrite lower upper.
move=> x x_small.
have x0 := real_seminorm_nonnegative hNX.1 x.
have scale0 : 0 < s i by rewrite mulr_gt0 ?exprn_gt0 ?invr_gt0 ?ltr0n.
have scale1 : s i <= 1.
  have inv20 : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
  have inv21 : (2:R)^-1 <= 1 by rewrite -[leRHS]invr1 (@lef_pV2 R _ _ (ltr0n R 2) ltr01) ler1n.
  have h := ler_wpM2r (ltW r0) (exprn_ile1 i inv20 inv21).
  by move: h; rewrite mul1r=> h; exact: le_trans h r1.
have segment t : 0 <= t <= 1 -> NX (0+t*:x) <= s i/4.
  move=> /andP [t0 t1]; rewrite add0r (real_seminorm_scale hNX.1) (ger0_norm t0).
  exact: le_trans (ler_wpM2r x0 t1) (ltac:(by rewrite mul1r; exact: le_trans x_small upper)).
have on_domain t ht := (high_diff i _ (segment t ht)).1.
have top_bound t (ht : 0 <= t <= 1) : NY (term k.+1 x (D i k.+1 (0+t*:x))) <= B*(NX x)^+k.+1.
  exact: le_trans (taylor_diagonal_bound _ _) (ler_wpM2r (exprn_ge0 _ x0) (high_diff i _ (segment t ht)).2).
have taylor := @norm_taylor_diagonal_remainder_bound R X Y NX NY hNX hNY Z ev ZN hZ
  (A i) (v i) (D i) 0 x k (B*(NX x)^+k.+1) (regular i) (continuous_top i) on_domain top_bound.
have full_T : norm_taylor_value ev (D i) 0 x k.+1 =
    norm_taylor_value ev (D i) 0 x k + term k.+1 x (D i k.+1 0).
  by rewrite /norm_taylor_value big_ord_recr.
rewrite add0r in taylor.
have to_degree_k : NY (v i x - norm_taylor_value ev (D i) 0 x k) <= 3*B*(NX x)^+k.+1.
  have eq : v i x-norm_taylor_value ev (D i) 0 x k =
      (v i x-norm_taylor_value ev (D i) 0 x k.+1)+term k.+1 x (D i k.+1 0).
    by rewrite full_T opprD addrA subrK.
  have centre := top_bound 0 (ltac:(by rewrite lexx ler01)).
  rewrite scale0r addr0 in centre.
  rewrite eq; apply: le_trans (real_seminorm_triangle hNY.1 _ _) (le_trans (lerD taylor centre) _).
  have algebra : 2*(B*(NX x)^+k.+1)+B*(NX x)^+k.+1 = 3*B*(NX x)^+k.+1 by ring.
  by rewrite algebra.
have nx_le_scale : NX x <= s i.
  apply: le_trans (le_trans x_small upper) _.
  have one_le_four : (1:R) <= 4 by rewrite ler1n.
  have bound := @ler_wpM2l R (s i) (ltW scale0) _ _ one_le_four.
  rewrite mulr1 in bound.
  by rewrite ler_pdivrMr ?ltr0n.
have difference : NY (norm_taylor_value ev (D i) 0 x k-polynomial x k) <= 2*M*k.+1%:R*(s i)^+k.+2.
  rewrite /norm_taylor_value -sumrB.
  apply: le_trans (real_seminorm_sum hNY.1 _) _.
  have each (j : 'I_k.+1) : NY (term j x (D i j 0)-term j x (J j)) <= 2*M*(s i)^+k.+2.
    rewrite -scalerBr -(linB (hom_linear (@ev j [ffun _ : 'I_j => x]))).
    apply: le_trans (taylor_diagonal_bound _ _) _.
    have c0 : 0 <= 2*M*(s i)^+(k.+2-j) :=
      mulr_ge0 (mulr_ge0 (ler0n R 2) M0) (exprn_ge0 _ (ltW scale0)).
    apply: le_trans (ler_wpM2r (exprn_ge0 j x0) (jets i j (ltn_ord j))) _.
    apply: le_trans (ler_wpM2l c0 (lerXn2r j x0 (ltW scale0) nx_le_scale)) _.
    have regroup : 2*M*(s i)^+(k.+2-j)*(s i)^+j = 2*M*((s i)^+(k.+2-j)*(s i)^+j) by ring.
    rewrite regroup -exprD subnK; first exact: lexx.
    exact: leq_trans (ltnW (ltn_ord j)) (leqnSn _).
  have sum_bound : \sum_(j < k.+1) NY (term j x (D i j 0)-term j x (J j)) <=
      \sum_(j < k.+1) (2*M*(s i)^+k.+2).
    by apply: ler_sum=> j _; exact: each.
  apply: le_trans sum_bound _.
  rewrite sumr_const card_ord -mulr_natr le_eqVlt.
  apply/orP; left; apply/eqP; ring.
have decompose : v i x-polynomial x k = (v i x-norm_taylor_value ev (D i) 0 x k)+
    (norm_taylor_value ev (D i) 0 x k-polynomial x k).
  by rewrite [(_-_)+(_-_)]addrA subrK.
rewrite decompose; apply: le_trans (real_seminorm_triangle hNY.1 _ _) (le_trans (lerD to_degree_k difference) _).
have C0 : 0 <= 2*M*k.+1%:R := mulr_ge0 (mulr_ge0 (ler0n R 2) M0) (ler0n R _).
have first_bound := ler_wpM2l (mulr_ge0 (ler0n R 3) B0) (lerXn2r k.+1 x0 (ltW scale0) nx_le_scale).
have second_bound : (s i)^+k.+2 <= (s i)^+k.+1.
  have h := @ler_wpM2r R ((s i)^+k.+1) (exprn_ge0 _ (ltW scale0)) _ _ scale1.
  by rewrite -exprS mul1r in h.
apply: le_trans (lerD first_bound (ler_wpM2l C0 second_bound)) _.
rewrite -mulrDl.
have eight : s i < 8*rho.
  have h : s i < rho*8 by move: lower; rewrite ltr_pdivrMr ?ltr0n.
  by rewrite [8*rho]mulrC.
have mass := lerXn2r k.+1 (ltW scale0) (mulr_ge0 (ler0n R 8) (ltW rho0)) (ltW eight).
have power : ((8:R)*rho)^+k.+1 = 8^+k.+1*rho^+k.+1 by rewrite exprMn.
rewrite power in mass.
have c0 := addr_ge0 (mulr_ge0 (ler0n R 3) B0) C0.
have scaled := @ler_wpM2l R (3*B+2*M*k.+1%:R) c0 _ _ mass.
have regroup : (3*B+2*M*k.+1%:R)*(8^+k.+1*rho^+k.+1) = ((3*B+2*M*k.+1%:R)*8^+k.+1)*rho^+k.+1 by ring.
by rewrite regroup in scaled.
Qed.

End ComparisonDyadicTaylor.
