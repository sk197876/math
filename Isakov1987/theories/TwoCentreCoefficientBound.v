(** Isakov (1987), proof of Theorem 1, pp. 282–283 of the
    English translation. Apply Lemma 1 to the rescaled polynomial
    on the set where both Taylor expansions have small error. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions CoveringFamilyUP.
From Isakov1987 Require Import PolynomialSampling TwoCentreGoodLens TwoCentreNormalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoCentreCoefficientBound.
Variables (R : realType) (n r : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation ball := (@metric_open_ball R X).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation indices := (@isakov_lemma_1_degree_indices n r).
Local Notation d := #|indices|.
Local Notation coefficients := (R_n R d).
Local Notation value := (@isakov_lemma_1_polynomial_value R n r).
Local Notation rho x y := (N (y-x)).
Local Notation lens x y := (ball x (rho x y) `&` ball y (rho x y)).
Local Notation transform x y := (@isakov_1_normalise R n x y).

Theorem isakov_1_two_centre_coefficient_bound :
  exists q M : R, 0 < q /\ 0 < M /\
    forall (x y : X) (A B : set X) (c : coefficients) eta e,
      0 < rho x y -> 0 <= eta -> 0 <= e -> 2*eta*(2:R)^+n < q ->
      (L A <= eta%:E * L (ball x (rho x y)))%E ->
      (L B <= eta%:E * L (ball y (rho x y)))%E ->
      (forall z, (lens x y `\` (A `|` B)) z -> `|value c (transform x y z)| <= e) ->
      forall j : 'I_d, `|c j| <= M*e.
Proof.
have [q [M [q0 [M0 sample]]]] := @isakov_lemma_1_polynomial_sampling R n r.
exists q, M; split=> //; split=> // x y A B c eta e rho0 eta0 e0 small bound_A bound_B pointwise.
pose S := lens x y `\` (A `|` B).
pose gamma := 2*eta*(2:R)^+n.
have gamma0 : 0 <= gamma.
  exact: mulr_ge0 (mulr_ge0 (ler0n R _) eta0) (exprn_ge0 _ (ler0n R _)).
have exception := @isakov_1_two_centre_good_lens R n x y A B eta rho0 eta0 bound_A bound_B.
have [unit_y exception_normalised] := @isakov_1_normalise_good_lens R n x y S gamma rho0 exception.
have [samples [inside estimate]] := sample _ _ gamma unit_y (andb_true_intro (conj gamma0 small)) exception_normalised.
have sampled j : `|value c (samples j)| <= e.
  have [z Sz <-] := (inside j).2.
  exact: pointwise z Sz.
have all_samples : \big[Order.max/0]_j `|value c (samples j)| <= e.
  by apply: (big_ind (fun z : R => z <= e))=> // a b ha hb; rewrite ge_max ha hb.
move=> j; apply: le_trans (estimate c j) _.
exact (@ler_wpM2l R M (ltW M0) _ _ all_samples).
Qed.

Theorem isakov_1_two_centre_taylor_errors :
  exists q M : R, 0 < q /\ 0 < M /\
    forall (x y : X) (A B : set X) (c : coefficients) (f P Q : X -> R) eta sigma,
      0 < rho x y -> 0 <= eta -> 0 <= sigma -> 2*eta*(2:R)^+n < q ->
      (L A <= eta%:E * L (ball x (rho x y)))%E ->
      (L B <= eta%:E * L (ball y (rho x y)))%E ->
      (forall z, (ball x (rho x y) `\` A) z -> `|f z-P z| <= sigma*(N (z-x))^+r) ->
      (forall z, (ball y (rho x y) `\` B) z -> `|f z-Q z| <= sigma*(N (z-y))^+r) ->
      (forall z, value c (transform x y z) = P z-Q z) ->
      forall j : 'I_d, `|c j| <= M*(2*sigma*(rho x y)^+r).
Proof.
have [q [M [q0 [M0 bound]]]] := isakov_1_two_centre_coefficient_bound.
exists q, M; split=> //; split=> // x y A B c f P Q eta sigma rho0 eta0 sigma0 gamma mass_A mass_B P_error Q_error eval_c.
have e0 : 0 <= 2*sigma*(rho x y)^+r.
  exact: mulr_ge0 (mulr_ge0 (ler0n R _) sigma0) (exprn_ge0 _ (ltW rho0)).
apply: (bound x y A B c eta _ rho0 eta0 e0 gamma mass_A mass_B)=> z [[zx zy] good].
have not_A : ~ A z by move=> Az; apply: good; left.
have not_B : ~ B z by move=> Bz; apply: good; right.
have compare a : ball a (rho x y) z -> (N (z-a))^+r <= (rho x y)^+r.
  move=> close.
  have size : N (z-a) <= rho x y by move: close; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE; exact: ltW.
  have local0 := inner_norm_nonnegative IP (z-a).
  have scale0 := ltW rho0.
  by apply: lerXn2r; rewrite ?nnegrE.
have difference : P z-Q z = -(f z-P z)+(f z-Q z) by ring.
rewrite eval_c difference; apply: le_trans (ler_normD _ _) _.
rewrite normrN.
have a_le := le_trans (P_error z (conj zx not_A)) (@ler_wpM2l R sigma sigma0 _ _ (compare x zx)).
have b_le := le_trans (Q_error z (conj zy not_B)) (@ler_wpM2l R sigma sigma0 _ _ (compare y zy)).
apply: le_trans (lerD a_le b_le) _.
suff -> : sigma*(rho x y)^+r + sigma*(rho x y)^+r = 2*sigma*(rho x y)^+r by exact: lexx.
ring.
Qed.

End TwoCentreCoefficientBound.
