(** Whitney (1934), §12, pp. 72–73, the application of Lemma 1.
    A difference between the variable-order extension and a fixed
    Taylor extension is flat through order k at the closed set if
    its derivative remainders satisfy the indicated bounds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import Hom RealNormUP NormClassOneUP NormOpenDomainLaws NormDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearZero
  NormHigherDifferentialUP NormHigherDifferentialFields NormHigherDifferentialLocal NormClassHigherUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionBoundary.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hX : is_real_norm NX) (hY : is_real_norm NY).
Variable Z : nat -> lmodType R.
Variable ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y.
Variable ZN : forall i, Z i -> R.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variable A : set X.
Local Notation U := (~` A).
Variable k : nat.
Variable f : X -> Y.
Variable F : forall i, X -> Z i.

Theorem whitney_12_flat_difference :
  (forall a, A a -> f a = 0) ->
  (forall i a, (i <= k)%N -> A a -> F i a = 0) ->
  (forall i a, (i <= k)%N -> U a -> has_norm_higher_differential NX ev ZN U f i a (F i a)) ->
  (forall i, (i <= k)%N -> norm_class_zero NX (@ZN i) U (F i)) ->
  (forall i, (i <= k)%N -> forall a e, A a -> 0 < e -> exists d, 0 < d /\
    forall u, NX u < d -> @ZN i (F i (a+u)) <= e*(NX u)^+(k-i)) ->
  norm_class_higher NX NY ev ZN setT f k /\
  forall i a, (i <= k)%N -> A a -> has_norm_higher_differential NX ev ZN setT f i a 0.
Proof.
move=> f_on F_on derivatives continuous_off remainder.
have open_U x : U x -> norm_domain_interior NX U x.
  by move=> hx; exact: ((continuous_off 0%N (leq0n k) x hx).1).
have actual i : (i <= k)%N -> forall a, has_norm_higher_differential NX ev ZN setT f i a (F i a).
  elim: i=> [|i ih] i_k a.
  - split; first by [].
    case: (pselect (A a))=> on_A.
    + by rewrite (F_on 0%N a i_k on_A) (f_on a on_A) linear0.
    + exact: (derivatives 0%N a i_k on_A).2.
  - case: (pselect (A a))=> on_A.
    + have i_le := ltnW i_k.
      apply: (norm_higher_differential_field_step hX hY hZ (D:=F i) (L:=0)).
      * by move=> x _; exact: ih i_le x.
      * split.
        -- exact: norm_full_domain_interior.
        -- by exists 0; split; [exact: lexx | move=> x; rewrite hom_zeroE (real_seminorm_zero (continuous_multilinear_norm_is_norm hY (hZ i)).1) mul0r].
        -- move=> e e0.
           have [d [d0 bound]] := remainder i i_le a e on_A e0.
           exists (Num.min d 1); split; first by rewrite lt_min d0 ltr01.
           move=> u _; rewrite lt_min=> /andP [u_d u1].
           rewrite (F_on i a i_le on_A) hom_zeroE !subr0.
           apply: le_trans (bound u u_d) _.
           have diff0 : (0 < k-i)%N by rewrite subn_gt0.
           have Nu0 := real_seminorm_nonnegative hX.1 u.
           have power : (NX u)^+(k-i) <= NX u.
             rewrite -(prednK diff0) exprS.
             exact: ler_piMr Nu0 (exprn_ile1 _ Nu0 (ltW u1)).
           exact (@ler_wpM2l R e (ltW e0) _ _ power).
      * by move=> u v; rewrite (F_on i.+1 a i_k on_A) hom_zeroE !linear0.
    + exact: (norm_higher_differential_open_restriction hX hY hZ f
        (fun _ _ => I) open_U on_A (F i.+1 a)).2 (derivatives i.+1 a i_k on_A).
have continuous i : (i <= k)%N -> norm_class_zero NX (@ZN i) setT (F i).
  move=> i_k a _; split; first exact: norm_full_domain_interior.
  move=> e e0.
  case: (pselect (A a))=> on_A.
  - have half_pos : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
    have [d [d0 bound]] := remainder i i_k a (e/2) on_A half_pos.
    exists (Num.min d 1); split; first by rewrite lt_min d0 ltr01.
    move=> u _; rewrite lt_min=> /andP [ud u1].
    rewrite (F_on i a i_k on_A) subr0.
    apply: le_lt_trans (bound u ud) _.
    have power : (NX u)^+(k-i) <= 1.
      exact: exprn_ile1 _ (real_seminorm_nonnegative hX.1 u) (ltW u1).
    have upper := @ler_wpM2l R (e/2) (ltW half_pos) _ _ power.
    lra.
  - have [[r [r0 ball]] cont] := continuous_off i i_k a on_A.
    have [d [d0 bound]] := cont e e0.
    exists (Num.min d r); split; first by rewrite lt_min d0 r0.
    by move=> u _; rewrite lt_min=> /andP [ud ur]; exact: bound u (ball u ur) ud.
have continuous_f : norm_class_zero NX NY setT f.
  move=> a _; split; first exact: norm_full_domain_interior.
  move=> e e0; have [d [d0 closeness]] := (continuous 0%N (leq0n k) a I).2 e e0.
  exists d; split=> // u _ ud.
  have value x : f x = @ev 0%N [ffun => 0] (F 0%N x).
    exact: esym (actual 0%N (leq0n k) x).2.
  rewrite !value -raddfB -(continuous_multilinear_zero_norm hY (hZ 0%N)).
  exact: closeness u I ud.
split.
- split; first exact: continuous_f.
  exists (F k); split; last exact: continuous k (leqnn k).
  by move=> a _; exact: actual k (leqnn k) a.
- move=> i a i_k on_A.
  by rewrite -(F_on i a i_k on_A); exact: actual i i_k a.
Qed.

End InfiniteExtensionBoundary.
