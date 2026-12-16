(** MK2, Lemma 6.11, p. 18, the pointwise estimate for (3).
    The coefficient error multiplies the second derivative, and the
    first partial of the coefficient multiplies the first derivative.
    The finite coordinate count supplies a dimension-only constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm UniformEllipticCoefficients.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section CoefficientPerturbationPointwise.
Variables (R : realType) (m k : nat).
Local Notation Y := (R_n R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Variables (A DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> R).
Variables (G : 'I_m -> 'I_k -> R) (W : 'I_m -> 'I_m -> 'I_k -> R).
Local Notation term i j a b := (A i j a b * W i a b + DA i j a b * G a b).

Definition mk2_6_11_coordinate_perturbation : Y :=
  [ffun j => \sum_(i < m) \sum_(a < m) \sum_(b < k) term i j a b].

Theorem mk2_6_11_coordinate_perturbation_bound (epsilon Lambda g w : R) :
  0 <= epsilon -> 0 <= Lambda ->
  (forall i j a b, `|A i j a b| <= epsilon) ->
  (forall i j a b, `|DA i j a b| <= Lambda) ->
  (forall a b, `|G a b| <= g) ->
  (forall i a b, `|W i a b| <= w) ->
  NY mk2_6_11_coordinate_perturbation <= (k * m * m * k)%:R * (epsilon*w+Lambda*g).
Proof.
move=> he hLambda hA hDA hG hW.
pose K := epsilon*w+Lambda*g.
have hTerm i j a b : `|term i j a b| <= K.
  apply: le_trans (ler_normD _ _) _.
  rewrite !normrM /K; apply: lerD.
  - exact: (ler_pM (normr_ge0 _) (normr_ge0 _) (hA i j a b) (hW i a b)).
  exact: (ler_pM (normr_ge0 _) (normr_ge0 _) (hDA i j a b) (hG a b)).
have hCoord j : `|mk2_6_11_coordinate_perturbation j| <=
    \sum_(i < m) \sum_(a < m) \sum_(b < k) K.
  rewrite /mk2_6_11_coordinate_perturbation ffunE.
  apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> i _.
  apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> a _.
  apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> b _.
  exact: hTerm.
have h := @euclidean_norm_coordinate_sum R k mk2_6_11_coordinate_perturbation.
apply: le_trans h _.
have e : (\sum_(j < k) \sum_(i < m) \sum_(a < m) \sum_(b < k) K) =
    (k * m * m * k)%:R * K.
  by rewrite !sumr_const !card_ord mulr_natl -!mulrnA !mulnA.
rewrite -e.
by apply: ler_sum=> j _; exact: hCoord.
Qed.
End CoefficientPerturbationPointwise.
