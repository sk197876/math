(** Whitney (1934), §12, (12.2) and the application of Lemma 1,
    pp. 72–73. Flatness of the difference from a finite-order
    extension transfers its derivatives to the infinite extension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals.
From Federer Require Import Hom RealNormUP NormClassOneUP ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearZero NormClassHigherUP NormClassHigherFields NormClassHigherArithmetic
  NormClassHigherRestriction NormHigherDifferentialUP NormHigherDifferentialArithmetic
  NormHigherDifferentialLocal NormHigherDifferentialUnique.
From Whitney1934 Require Import InfiniteExtensionBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionComparison.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hX : is_real_norm NX) (hY : is_real_norm NY).
Variable Z : nat -> lmodType R.
Variable ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y.
Variable ZN : forall i, Z i -> R.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variable A : set X.
Local Notation U := (~` A).
Variable k : nat.
Variables f g : X -> Y.
Local Notation difference := (fun x => g x-f x).

Theorem whitney_12_transfer_finite_order :
  norm_class_higher NX NY ev ZN setT f k ->
  norm_class_higher NX NY ev ZN U g k ->
  (forall a, A a -> g a = f a) ->
  (forall i a e, (i <= k)%N -> A a -> 0 < e -> exists d, 0 < d /\
    forall u (z : Z i), NX u < d -> U (a+u) ->
      has_norm_higher_differential NX ev ZN U difference i (a+u) z ->
      @ZN i z <= e*(NX u)^+(k-i)) ->
  norm_class_higher NX NY ev ZN setT g k /\
  forall i a (z : Z i), (i <= k)%N -> A a ->
    has_norm_higher_differential NX ev ZN setT f i a z ->
    has_norm_higher_differential NX ev ZN setT g i a z.
Proof.
move=> smooth_f smooth_g same estimates.
have open_U := fun x Ux => (smooth_g.1 x Ux).1.
have smooth_f_U := norm_class_higher_open_restriction hX hY hZ (fun _ _ => I) open_U smooth_f.
have diff_E : difference = (fun x => g x+(-1)*:f x).
  by apply: funext=> x; rewrite scaleN1r.
have smooth_diff : norm_class_higher NX NY ev ZN U difference k.
  have f_neg := @norm_class_higher_scale R X Y NX NY hX hY Z ev ZN hZ U k f (-1) smooth_f_U.
  rewrite diff_E.
  exact (@norm_class_higher_add R X Y NX NY hX hY Z ev ZN hZ U k g (fun x => (-1)*:f x) smooth_g f_neg).
have [D [diff_D continuous_D]] := norm_class_higher_fields hX hY hZ smooth_diff.
pose F i x : Z i := if pselect (A x) then 0 else D i x.
have F_on i x : A x -> F i x = 0 by move=> Ax; rewrite /F; case: pselect.
have F_off i x : U x -> F i x = D i x by move=> Ux; rewrite /F; case: pselect.
have zero_on a : A a -> difference a = 0 by move=> Aa; rewrite (same a Aa) subrr.
have actual_off i a : (i <= k)%N -> U a -> has_norm_higher_differential NX ev ZN U difference i a (F i a).
  by move=> ik Ua; rewrite F_off //; exact: diff_D.
have continuous_off i : (i <= k)%N -> norm_class_zero NX (@ZN i) U (F i).
  move=> ik x Ux; have [inside cont] := continuous_D i ik x Ux.
  split; first exact: inside.
  move=> e e0; have [d [d0 bound]] := cont e e0.
  exists d; split=> // u Uxu ud.
  by rewrite !F_off //; exact: bound.
have remainder i : (i <= k)%N -> forall a e, A a -> 0 < e -> exists d, 0 < d /\
    forall u, NX u < d -> @ZN i (F i (a+u)) <= e*(NX u)^+(k-i).
  move=> ik a e Aa e0; have [d [d0 bound]] := estimates i a e ik Aa e0.
  exists d; split=> // u ud.
  case: (pselect (A (a+u)))=> on_A.
  - rewrite F_on // (real_seminorm_zero (continuous_multilinear_norm_is_norm hY (hZ i)).1).
    exact: mulr_ge0 (ltW e0) (exprn_ge0 _ (real_seminorm_nonnegative hX.1 _)).
  - exact: bound u _ ud on_A (actual_off i _ ik on_A).
have [smooth_flat flat] := @whitney_12_flat_difference R X Y NX NY hX hY Z ev ZN hZ A k difference F
  zero_on (fun i a _ => F_on i a) actual_off continuous_off remainder.
have sum_E : g = (fun x => difference x+f x) by apply: funext=> x; rewrite subrK.
split.
- rewrite sum_E.
  exact (@norm_class_higher_add R X Y NX NY hX hY Z ev ZN hZ setT k difference f smooth_flat smooth_f).
- move=> i a z ik Aa diff_z.
  have field_diff x (_ : setT x) :
      has_norm_higher_differential NX ev ZN setT difference i x (F i x).
    case: (pselect (A x))=> Ax.
    - by rewrite F_on //; exact: flat.
    - have Ux : U x := Ax.
      exact: (norm_higher_differential_open_restriction hX hY hZ difference
        (fun _ _ => I) open_U Ux (F i x)).2 (actual_off i x ik Ux).
  have [Df [actual_f _]] := norm_class_higher_fields hX hY hZ smooth_f.
  have at_a := @norm_higher_differential_field_add R X Y NX NY hX hY Z ev ZN hZ setT i
    difference f (F i) (Df i) field_diff (actual_f i ik) a I.
  have equality := norm_higher_differential_unique hX hY hZ (actual_f i ik a I) diff_z.
  by rewrite sum_E -(add0r z) -equality -(F_on i a Aa).
Qed.

End InfiniteExtensionComparison.
