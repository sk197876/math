(** MK2, Lemma 6.11, pp. 18–19. Absorption in the second-derivative
    bound and the open part of the continuity argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP
  AlgebraUP AlgebraInverseUP AlgebraInverse AlgebraInverseDifference Bilinear
  PartialFunctionUP NormAlgebraInverseOpen NormSequenceConvergence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [mk2_6_11_second_derivative_absorption]: Lemma 6.11,
    p. 18, from (eq:L1:laplacian), (eq:L1:perturbation), and
    (eq:L1:gradient) to (eq:L1:second-derivatives).
    z0, z1, z2 are the norms of the first three weak jets and f
    is the norm of the right-hand side. *)
Lemma mk2_6_11_second_derivative_absorption (R : realType)
    (z0 z1 z2 f eps Lam D1 D2 D3 : R) :
  0 <= z0 -> 0 <= z1 -> 0 <= z2 ->
  0 <= eps -> 0 <= Lam -> 0 <= D1 -> 0 <= D2 ->
  D1 * D2 * eps <= 1 / 2 ->
  z0 + z1 + z2 <= D1 * (f + D2 * (eps * z2 + Lam * z1)) ->
  z1 <= D3 * f ->
  z0 + z1 + z2 <= 2 * D1 * (1 + D2 * D3 * Lam) * f.
Proof.
move=> hz0 hz1 hz2 heps hLam hD1 hD2 hSmall hFull hGrad.
have hZ : z2 <= z0 + z1 + z2 by rewrite addrC lerDl addr_ge0.
have hGrad' := ler_wpM2l hLam hGrad.
have hData : D1 * (f + D2 * (eps * z2 + Lam * z1)) <=
    D1 * (f + D2 * (eps * z2 + Lam * (D3 * f))).
  exact: (ler_wpM2l hD1 (lerD (lexx f)
    (ler_wpM2l hD2 (lerD (lexx (eps * z2)) hGrad')))).
have hZ' := ler_wpM2r hz2 hSmall.
have hHalf : (1 / 2 : R) * z2 <= (1 / 2) * (z0 + z1 + z2).
  by apply: ler_wpM2l=> //; rewrite divr_ge0 ?ler0n.
have hAbsorb : z0 + z1 + z2 <= D1 * (1 + D2 * D3 * Lam) * f +
    (1 / 2) * (z0 + z1 + z2).
  apply: le_trans (le_trans hFull hData) _.
  have -> : D1 * (f + D2 * (eps * z2 + Lam * (D3 * f))) =
      D1 * (1 + D2 * D3 * Lam) * f + (D1 * D2 * eps) * z2 by ring.
  exact: lerD (lexx _) (le_trans hZ' hHalf).
have -> : 2 * D1 * (1 + D2 * D3 * Lam) * f =
    2 * (D1 * (1 + D2 * D3 * Lam) * f) by ring.
lra.
Qed.

(** Source for [mk2_6_11_invertibility_open]: Lemma 6.11, p. 19.
    For a continuous path in a Banach operator algebra, the
    invertible parameters form an open set. Apply this to a
    Dirichlet path after identifying the codomain with the domain
    using the initial isomorphism. *)
Lemma mk2_6_11_invertibility_open (R : realType) (P : topologicalType)
    (A : algebra R)
    (N : A -> R) (hN : is_real_norm N)
    (hM : forall u v, N (alg_mul A u v) <= N u * N v)
    (hComplete : is_complete_metric_space (real_norm_metric_space hN))
    (S : P -> real_norm_metric_space hN) :
  continuous S ->
  open [set t : P | exists T, is_two_sided_algebra_inverse (S t) T].
Proof.
move=> hS.
have hOpen := norm_algebra_inverse_domain_open hM hComplete.
have hEq :
    [set t : P | exists T, is_two_sided_algebra_inverse (S t) T] =
    S @^-1` [set z : real_norm_metric_space hN |
      partial_function_domain (algebra_inverse A) z].
  apply/seteqP; split=> t /= ht.
    exact: (algebra_inverse_domain (S t)).2 ht.
  exact: (algebra_inverse_domain (S t)).1 ht.
by rewrite hEq; apply: open_comp.
Qed.

Section InvertibleLimit.
Variables (R : realType) (A : algebra R) (N : A -> R).
Hypothesis hN : is_real_norm N.
Hypothesis hM : forall u v, N (alg_mul A u v) <= N u * N v.
Hypothesis hComplete : is_complete_metric_space (real_norm_metric_space hN).
Local Notation M := (real_norm_metric_space hN).
Local Notation prod := (alg_mul A).
Local Notation one := (alg_one A).

(** Source for [mk2_6_11_invertibility_limit]: Lemma 6.11, p. 19.
    Uniform bounds on the inverse give Cauchy convergence for solutions
    with a fixed right-hand side. Work in the Banach algebra obtained
    by identifying the domain and codomain through the initial inverse. *)
Lemma mk2_6_11_invertibility_limit (u v : nat -> A) (z : A) (C : R) :
  0 <= C -> (forall n, is_two_sided_algebra_inverse (u n) (v n)) ->
  (forall n, N (v n) <= C) ->
  ((fun n => (u n : M)) @ \oo --> (z : M)) ->
  exists w : M, ((fun n => (v n : M)) @ \oo --> w) /\
    is_two_sided_algebra_inverse z w.
Proof.
move=> hC hInv hv hU.
have h0 := real_seminorm_nonnegative hN.1.
have hUE := (@norm_sequence_convergence_epsilon R A N hN u z).1 hU.
have hDiff n m : N (v n - v m) <= C * C * N (u n - u m).
  rewrite (algebra_inverse_difference (hInv m) (hInv n)).
  apply: le_trans (hM _ _) _.
  have h1 := le_trans (hM (u m - u n) (v n))
    (ler_wpM2l (h0 _) (hv n)).
  have h2 := le_trans (ler_wpM2l (h0 _) h1)
    (ler_wpM2r (mulr_ge0 (h0 _) hC) (hv m)).
  by move: h2; rewrite (real_seminorm_subtract hN.1 (u m)) mulrAC mulrA.
have hCauchy : cauchy ((fun n => (v n : M)) @ \oo).
  apply: cauchy_exP=> e he.
  have hD : 0 < 2 * (C * C + 1) by rewrite mulr_gt0 ?ltr0n //; nra.
  have hSmall : 0 < e / (2 * (C * C + 1)) by rewrite divr_gt0.
  have [j hj] := hUE _ hSmall.
  exists (v j : M); exists j=> // n hn.
  rewrite ballEmdist /=.
  change (is_true (N (v j - v n) < e)).
  apply: le_lt_trans (hDiff j n) _.
  have eU : u j - u n = (u j - z) - (u n - z) by rewrite opprB addrA subrK.
  have hsum : N (u j - u n) < e / (2 * (C*C + 1)) + e / (2 * (C*C + 1)).
    rewrite eU; apply: le_lt_trans (real_seminorm_triangle hN.1 _ _) _.
    by rewrite (real_seminorm_negate hN.1); exact: ltrD (hj j (leqnn _)) (hj n hn).
  have hSquare : C*C < C*C+1 by rewrite ltrDl.
  have hNorm := ler_wpM2r (h0 (u j - u n)) (ltW hSquare).
  apply: le_lt_trans hNorm _.
  have hZ : 0 < C*C + 1 by nra.
  rewrite [X in X < e]mulrC -ltr_pdivlMr //.
  have eEq : e / (2 * (C*C + 1)) + e / (2 * (C*C + 1)) = e / (C*C + 1).
    by field; rewrite gt_eqF.
  by move: hsum; rewrite eEq.
have hProperNat : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have hProper := @fmap_proper_filter nat M v \oo hProperNat.
have [w hw] := hComplete hProper hCauchy.
exists w; split=> //.
have hWE := (@norm_sequence_convergence_epsilon R A N hN v w).1 hw.
have hVanishing e : 0 < e ->
    N (prod z w - one) < e /\ N (prod w z - one) < e.
  move=> he.
  pose d := e / (N z + C + 1).
  have hD : 0 < N z + C + 1 by move: (h0 z); lra.
  have hd : 0 < d by rewrite /d divr_gt0.
  have [j hj] := hUE d hd.
  have [l hl] := hWE d hd.
  pose n := maxn j l.
  have hn := hj n (leq_maxl _ _).
  have hW := hl n (leq_maxr _ _).
  have hUz : N (z - u n) <= d by rewrite (real_seminorm_subtract hN.1); exact: ltW.
  have hWz : N (w - v n) <= d by rewrite (real_seminorm_subtract hN.1); exact: ltW.
  have hbL : N (prod z (w - v n)) <= N z * d :=
    le_trans (hM _ _) (ler_wpM2l (h0 z) hWz).
  have hbR : N (prod (z - u n) (v n)) <= C * d.
    rewrite mulrC; exact: (le_trans (hM _ _) (ler_pM (h0 _) (h0 _) hUz (hv n))).
  have hbL' : N (prod (w - v n) z) <= N z * d.
    rewrite mulrC; exact: (le_trans (hM _ _) (ler_wpM2r (h0 z) hWz)).
  have hbR' : N (prod (v n) (z - u n)) <= C * d :=
    le_trans (hM _ _) (ler_pM (h0 _) (h0 _) (hv n) hUz).
  have hdSum : N z * d + C * d < e.
    rewrite -mulrDl /d mulrA ltr_pdivrMr //.
    by rewrite [X in _ < X]mulrC ltr_pM2r // ltrDl.
  split.
  - have -> : prod z w - one = prod z (w - v n) + prod (z - u n) (v n).
      by rewrite (bilBr (alg_bilinear A)) (bilBl (alg_bilinear A)) addrA subrK
        (hInv n).1.
    exact: le_lt_trans (le_trans (real_seminorm_triangle hN.1 _ _) (lerD hbL hbR)) hdSum.
  - have -> : prod w z - one = prod (w - v n) z + prod (v n) (z - u n).
      by rewrite (bilBl (alg_bilinear A)) (bilBr (alg_bilinear A)) addrA subrK
        (hInv n).2.
    exact: le_lt_trans (le_trans (real_seminorm_triangle hN.1 _ _) (lerD hbL' hbR')) hdSum.
have hZero y : (forall e, 0 < e -> N y < e) -> y = 0.
  move=> h; apply: hN.2; apply/eqP; rewrite eq_le (h0 y) andbT.
  by rewrite leNgt; apply/negP=> hy; have := h _ hy; rewrite ltxx.
split; apply/eqP; rewrite -subr_eq0; apply/eqP; apply: hZero.
- by move=> e he; exact: (hVanishing e he).1.
- by move=> e he; exact: (hVanishing e he).2.
Qed.
End InvertibleLimit.

(** Source for [mk2_6_11_continuation]: Lemma 6.11, p. 19.
    The isomorphism set is relatively open by the Neumann series
    and relatively closed by the uniform inverse bound and completeness.
    It therefore contains the entire closed connected parameter set
    containing the initial isomorphism. *)
Theorem mk2_6_11_continuation (R : realType) (P : topologicalType)
    (A : algebra R) (N : A -> R) (hN : is_real_norm N)
    (hM : forall u v, N (alg_mul A u v) <= N u * N v)
    (hComplete : is_complete_metric_space (real_norm_metric_space hN))
    (S : P -> real_norm_metric_space hN) (I : set P) (t0 : P) (C : R) :
  continuous S -> closed I -> connected I -> I t0 ->
  (exists T, is_two_sided_algebra_inverse (S t0) T) ->
  0 <= C ->
  (forall t T, I t -> is_two_sided_algebra_inverse (S t) T -> N T <= C) ->
  forall t, I t -> exists T, is_two_sided_algebra_inverse (S t) T.
Proof.
move=> hS hClosed hConnected ht0 hInv0 hC hUniform.
pose O := [set t : P | exists T, is_two_sided_algebra_inverse (S t) T].
pose J := I `&` O.
have hOpen : open O := mk2_6_11_invertibility_open hM hComplete hS.
have hJ : closed J.
  apply/closure_id; apply/seteqP; split; first exact: subset_closure.
  move=> t ht.
  have hI : I t.
    have hSub : J `<=` I by move=> x [].
    have h := closureS hSub ht.
    by move: h; rewrite -((closure_id I).1 hClosed).
  split=> //.
  pose r n := ((n.+1)%:R)^-1 : R.
  have hr n : 0 < r n by rewrite /r invr_gt0 ltr0n.
  have hPick n : exists p, J p /\ ball (S t) (r n) (S p).
    have hb : nbhs (S t) (ball (S t) (r n)).
      by apply/nbhs_ballP; exists (r n); first exact: hr.
    have hpre := hS t _ hb.
    by move: ht; rewrite closureEnbhs=> h;
      exact: (h J _ (fun x hx=> hx) hpre).
  have [p hp] := choice hPick.
  have [v hv] := choice (fun n => (hp n).1.2).
  have hSequence : (fun n => S (p n)) @ \oo --> S t.
    apply/cvg_ballP=> e he.
    pose j := Num.bound e^-1.
    have hji : e^-1 < j%:R.
      by apply: archi_boundP; rewrite invr_ge0; exact: ltW.
    exists j=> // n hn.
    have hSmall : r n < e.
      have hNn : e^-1 < n.+1%:R.
        apply: lt_le_trans hji _.
        by rewrite ler_nat; exact: leq_trans hn (leqnSn _).
      rewrite /r -div1r ltr_pdivrMr ?ltr0n //.
      by move: hNn; rewrite -(ltr_pM2l he) mulfV ?gt_eqF.
    move: (hp n).2; rewrite !ballEmdist.
    exact: (fun h => lt_trans h hSmall).
  have [w [_ hw]] := mk2_6_11_invertibility_limit hM hComplete hC hv
    (fun n => hUniform _ _ (hp n).1.1 (hv n)) hSequence.
  by exists w.
have hNonempty : J !=set0 by exists t0.
have hRelativeOpen : exists2 B, open B & J = I `&` B by exists O.
have hRelativeClosed : exists2 B, closed B & J = I `&` B.
  exists J=> //; apply/seteqP; split=> x hx.
    by split=> //; exact: hx.1.
  exact: hx.2.
have hAll := hConnected J hNonempty hRelativeOpen hRelativeClosed.
move=> t ht.
have h := ht; rewrite -hAll in h.
exact: h.2.
Qed.
