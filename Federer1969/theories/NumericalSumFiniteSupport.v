(** Federer (1969), 4.1.28, pp. 385–386:
    finite integer fibre and line sums use
    the original finite-sum and zero-support rules
    of 2.1.1(1)–(5), p. 52. These
    supporting identities retain an arbitrary original
    index set, with a supplied finite active
    carrier. No enumeration defines the original
    arbitrary numerical sum. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal.
From Federer Require Import NonnegativeSum NonnegativeSumSupport
  NonnegativeSumRestriction NumericalSum ExtendedRealPartial PositiveDifferenceFunctional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [nonnegative_sum_finite_support]: supporting
    finite active-carrier evaluation for the sums
    in 4.1.28, pp. 385–386, by
    the original finite and grouping rules
    of 2.1.1, pp. 52–53. *)
Lemma nonnegative_sum_finite_support (R : realType) (I : choiceType)
    (C : set I) (F : {fset I}) (f : I -> \bar R) :
  (forall x, x \in F -> C x) ->
  (forall x, C x -> 0 <= f x) ->
  (forall x, C x -> x \notin F -> f x = 0) ->
  nonnegative_sum C f = \sum_(x <- F) f x.
Proof.
move=> hContained hPositive hOff.
have hIntersection : C `&` [set x | x \in F] = [set x | x \in F].
  apply/seteqP; split; first by move=> x [_ hx].
  move=> x hx; split; first exact: (hContained x hx); exact: hx.
have hOutside : nonnegative_sum (C `\` [set x | x \in F]) f = 0.
  apply: nonnegative_sum_zero => x [hCx hNot].
  apply: hOff hCx _; by apply/negP => hx; exact: hNot hx.
have hSplit := @nonnegative_sum_split R I C [set x | x \in F] f hPositive.
rewrite hIntersection hOutside adde0 in hSplit.
rewrite hSplit; apply: nonnegative_sum_finite => x hx.
exact: hPositive x (hContained x hx).
Qed.

(** Source for [numerical_sum_real_finite_support]: the
    actual signed finite-sum value used for
    the integer line coefficients in 4.1.28,
    pp. 385–386. The original indexing
    set may be uncountable; only its
    nonzero contribution has finite carrier. *)
Theorem numerical_sum_real_finite_support (R : realType) (I : choiceType)
    (C : set I) (F : {fset I}) (f : I -> R) :
  (forall x, x \in F -> C x) ->
  (forall x, C x -> x \notin F -> f x = 0%R) ->
  numerical_sum C (fun x => (f x)%:E) = Some (\sum_(x <- F) f x)%R%:E.
Proof.
move=> hContained hOff.
have hPositive x : C x -> 0 <= (Order.max (f x) 0%R)%:E.
  move=> _; by rewrite lee_fin le_max lexx orbT.
have hNegative x : C x -> 0 <= (Order.max (-f x) 0%R)%:E.
  move=> _; by rewrite lee_fin le_max lexx orbT.
have hPositiveOff x : C x -> x \notin F -> (Order.max (f x) 0%R)%:E = 0.
  move=> hx hNot; by rewrite (hOff x hx hNot) maxxx.
have hNegativeOff x : C x -> x \notin F -> (Order.max (-f x) 0%R)%:E = 0.
  move=> hx hNot; by rewrite (hOff x hx hNot) oppr0 maxxx.
have hP : nonnegative_sum C (fun x => extended_positive_part ((f x)%:E)) =
    (\sum_(x <- F) Order.max (f x) 0%R)%R%:E.
  have hEqual : nonnegative_sum C (fun x => extended_positive_part ((f x)%:E)) =
      nonnegative_sum C (fun x => (Order.max (f x) 0%R)%:E).
    apply: nonnegative_sum_ext => x _.
    by rewrite /extended_positive_part -EFin_max.
  rewrite hEqual (@nonnegative_sum_finite_support R I C F _
    hContained hPositive hPositiveOff) sumEFin.
  reflexivity.
have hN : nonnegative_sum C (fun x => extended_negative_part ((f x)%:E)) =
    (\sum_(x <- F) Order.max (-f x) 0%R)%R%:E.
  have hEqual : nonnegative_sum C (fun x => extended_negative_part ((f x)%:E)) =
      nonnegative_sum C (fun x => (Order.max (-f x) 0%R)%:E).
    apply: nonnegative_sum_ext => x _.
    by rewrite /extended_negative_part /extended_positive_part -EFinN -EFin_max.
  rewrite hEqual (@nonnegative_sum_finite_support R I C F _
    hContained hNegative hNegativeOff) sumEFin.
  reflexivity.
rewrite /numerical_sum hP hN.
change (Some ((\sum_(x <- F) Order.max (f x) 0%R)-
    (\sum_(x <- F) Order.max (-f x) 0%R))%R%:E =
    Some (\sum_(x <- F) f x)%R%:E).
congr (Some _); congr (_%:E); rewrite -sumrB.
apply: eq_bigr => x _.
exact: (congr1 (fun g : I -> R => g x) (@positive_parts_difference R I f)).
Qed.
