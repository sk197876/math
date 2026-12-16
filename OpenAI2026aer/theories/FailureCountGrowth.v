(** OpenAI (2026), Lemma 7.2. Choice of constants for the comparison of the two counts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureCountGrowth.
Variable R : realType.

(** Source for [aer_failure_count_growth]: blueprint ce:failed,
    eq:ce:physicalparameters. Estimate the relative error in
    the upper area bound by a linear function of the slope. *)
Lemma aer_failure_count_growth m (C : R) :
    0 <= C <= 1 -> (1+C)^+m <= 1+2^+m* C.
Proof.
move=> /andP[cn c1].
elim: m=> [|m ih].
- by rewrite !expr0 mul1r lerDl.
have le : 1+C <= 2 by lra.
have hi := lerXn2r m (addr_ge0 ler01 cn) (ler0n R 2) le.
have paid := ler_wpM2r cn hi.
have step := lerD ih paid.
rewrite !exprS mulrDl mul1r [C*_]mulrC.
have eqn : 1+(2*2^+m)* C = 1+2^+m* C+2^+m* C by ring.
by rewrite eqn.
Qed.

(** Source for [aer_failure_count_loss]: blueprint
    eq:lt:weighted-scalar. The dependence of the variation
    on the unknown multiplicity is at most linear. *)
Lemma aer_failure_count_loss (K A B j : R) :
    0 <= K -> 0 <= A -> 0 <= B -> 0 <= j ->
    K+A*((8+4* j)* B) <= (K+A*(8* B))*(1+j).
Proof.
move=> kn an bn jn.
have eqn : (K+A*(8* B))*(1+j) =
    K+A*((8+4* j)* B)+(K* j+A*((4* j)* B)) by ring.
rewrite eqn lerDl.
exact (addr_ge0 (mulr_ge0 kn jn) (mulr_ge0 an (mulr_ge0 (mulr_ge0 (ler0n R 4) jn) bn))).
Qed.

(** Source for [aer_failure_count_variation]: blueprint
    eq:ce:physicalparameters. Keep the volume of the disk
    as a separate factor on both sides. *)
Lemma aer_failure_count_variation m (ell a K A B d j e c : R) :
    0 < ell -> 0 < a <= 1 -> 0 <= K -> 0 <= A -> 0 <= B ->
    0 <= d -> 0 <= j -> (K+A*(8* B))* d <= e* c ->
    (a* ell)^+m*((K+A*((8+4* j)* B))* d) <= e*(1+j)*(c* ell^+m).
Proof.
move=> ep /andP[ap a1] kn an bn dn jn paid.
have le := aer_failure_count_loss kn an bn jn.
have high := ler_wpM2r dn le.
rewrite [(_*(1+j))* d]mulrAC in high.
have price := le_trans high (ler_wpM2r (addr_ge0 ler01 jn) paid).
have size := lerXn2r m (ltW (mulr_gt0 ap ep)) (ltW ep) (ler_piMl (ltW ep) a1).
have nn : 0 <= (K+A*((8+4* j)* B))* d.
  exact (mulr_ge0 (addr_ge0 kn (mulr_ge0 an (mulr_ge0
    (addr_ge0 (ler0n R 8) (mulr_ge0 (ler0n R 4) jn)) bn))) dn).
have total := ler_pM (ltW (exprn_gt0 m (mulr_gt0 ap ep))) nn size price.
have eqn : ell^+m*(e* c*(1+j)) = e*(1+j)*(c* ell^+m) by ring.
by rewrite eqn in total.
Qed.
End FailureCountGrowth.
