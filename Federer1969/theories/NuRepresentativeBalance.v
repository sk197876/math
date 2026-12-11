(** Federer (1969), 4.2.26, p. 430. Reduce a positive multiplicity
    modulo nu, taking the positive residue at the even tie. *)
From mathcomp Require Import all_boot all_order all_algebra div reals lra.
From Federer Require Import VitaliNonmeasurableSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [nu_balanced_residue]: a residue of least absolute
    value in Federer 4.2.26, p. 430. The tie for even nu is positive. *)
Definition nu_balanced_residue (nu k : nat) : int :=
  let r := (k %% nu)%N in
  if (r <= nu - r)%N then Posz r else - Posz (nu - r).

(** Source for [nu_balanced_quotient]: the integer removed from the
    multiplicity by the reduction of Federer 4.2.26, p. 430. *)
Definition nu_balanced_quotient (nu k : nat) : nat :=
  let r := (k %% nu)%N in
  if (r <= nu - r)%N then (k %/ nu)%N else (k %/ nu).+1.

Section NuRepresentativeBalance.
Variable R : realType.
Variable nu : nat.
Hypothesis hnu : (0 < nu)%N.
Local Notation c := (nu%:R : R).

(** Source for [nu_balanced_nat_reconstruct]: the decomposition of a
    multiplicity into the representative coefficient and a multiple
    of nu in Federer 4.2.26, p. 430. *)
Lemma nu_balanced_nat_reconstruct k :
  ((nu_balanced_residue nu k)%:~R : R) +
    c * (nu_balanced_quotient nu k)%:R = k%:R.
Proof.
pose r := (k %% nu)%N.
have hrlt : (r < nu)%N by rewrite /r ltn_mod.
have hr : (r <= nu)%N := ltnW hrlt.
have e := congr1 (fun t : nat => (t%:R : R)) (divn_eq k nu).
rewrite natrD natrM -/r in e.
rewrite /nu_balanced_residue /nu_balanced_quotient -/r.
case: ifP => _.
- change ((r%:R : R) + c * (k %/ nu)%:R = k%:R).
  lra.
rewrite intrN.
change (- ((nu - r)%N%:R : R) + c * (k %/ nu).+1%:R = k%:R).
rewrite -addn1 natrD natrB //.
lra.
Qed.

(** Source for [nu_balanced_nat_magnitude]: the residue satisfies
    the nu/2 bound of Federer 4.2.26, p. 430. It also has mass at
    most the original coefficient, so reduction preserves summability. *)
Lemma nu_balanced_nat_magnitude k :
  `|((nu_balanced_residue nu k)%:~R : R)| <= c / 2 /\
  `|((nu_balanced_residue nu k)%:~R : R)| <= k%:R.
Proof.
pose r := (k %% nu)%N.
have hrlt : (r < nu)%N by rewrite /r ltn_mod.
have hr : (r <= nu)%N := ltnW hrlt.
have hrk : (r <= k)%N.
  have h := leq_addl (k %/ nu * nu)%N r.
  by rewrite /r -divn_eq in h.
have h2 : (0 : R) < 2 by rewrite ltr0n.
rewrite /nu_balanced_residue -/r.
case: ifP => hNear.
- change (`|(r%:R : R)| <= c / 2 /\ `|(r%:R : R)| <= k%:R).
  have hCast : (r%:R : R) <= (nu - r)%N%:R by rewrite ler_nat.
  rewrite natrB // in hCast.
  rewrite normr_nat; split; last by rewrite ler_nat.
  rewrite ler_pdivlMr //; lra.
have hBelow : (nu - r <= r)%N by apply: ltnW; rewrite ltnNge hNear.
have hCast : ((nu - r)%N%:R : R) <= r%:R by rewrite ler_nat.
rewrite intrN normrN.
change (`|((nu - r)%N%:R : R)| <= c / 2 /\
  `|((nu - r)%N%:R : R)| <= k%:R).
rewrite normr_nat; split.
- rewrite natrB // in hCast.
  rewrite ler_pdivlMr // natrB //; lra.
by rewrite ler_nat (leq_trans hBelow hrk).
Qed.

(** Source for [nu_balanced_nat_quotient_bound]: the quotient removed
    from the coefficient in Federer 4.2.26, p. 430, is summable
    whenever the original rectifiable multiplicity is summable. *)
Lemma nu_balanced_nat_quotient_bound k :
  ((nu_balanced_quotient nu k)%:R : R) <= 2 * k%:R.
Proof.
pose q := ((nu_balanced_quotient nu k)%:R : R).
pose r := ((nu_balanced_residue nu k)%:~R : R).
have hRec : r + c * q = k%:R := nu_balanced_nat_reconstruct k.
have hR : `|r| <= k%:R := (nu_balanced_nat_magnitude k).2.
have hNeg : -r <= k%:R.
  apply: (le_trans (ler_norm (-r)) _); by rewrite normrN.
have hNu : (1 : R) <= c by rewrite ler1n.
have hQ0 : 0 <= q by rewrite /q ler0n.
have hQ := ler_wpM2r hQ0 hNu; rewrite mul1r in hQ.
lra.
Qed.

(** Source for [nu_balanced_coefficient_triangle]: the norm of a
    nonzero integer multiple of nu is at least nu. The triangle
    comparison gives the minimality and strictness used in Federer
    4.2.26, pp. 430 and 432. *)
Local Lemma nu_balanced_coefficient_triangle (a : R) (k : int) :
  k != 0 -> c <= `|a| + `|a - c * k%:~R|.
Proof.
move=> hk.
have hk1 : 1 <= `|(k%:~R : R)|.
  rewrite leNgt; apply/negP => hSmall.
  have hI : @real_integers R (k%:~R) by exists k.
  have e : (k%:~R : R) = 0 := real_integers_small hI hSmall.
  have eZ : k = 0 by apply: (@intr_inj R); rewrite e mulr0z.
  by move: hk; rewrite eZ eqxx.
have hTri := ler_normD a (- (a - c * k%:~R)).
have e : a + - (a - c * k%:~R) = c * k%:~R by lra.
have hc : 0 < c by rewrite ltr0n.
rewrite e normrN normrM (ger0_norm (ltW hc)) in hTri.
have hL := ler_wpM2l (ltW hc) hk1; rewrite mulr1 in hL.
exact: (le_trans hL hTri).
Qed.

(** Source for [nu_balanced_real_coefficient_minimal]: the pointwise
    comparison |t| <= |t - nu q| on p. 430 of Federer 4.2.26. The
    coefficient t already satisfies the bound for a representative. *)
Lemma nu_balanced_real_coefficient_minimal (a : R) (k : int) :
  `|a| <= c / 2 -> `|a| <= `|a - c * k%:~R|.
Proof.
move=> hA; case: (eqVneq k 0) => [->|hk].
  by rewrite mulr0z mulr0 subr0.
have hTri := nu_balanced_coefficient_triangle a hk.
have h2 : (0 : R) < 2 by rewrite ltr0n.
move: hA; rewrite ler_pdivlMr // => hA.
lra.
Qed.

(** Source for [nu_balanced_real_coefficient_strict]: distinct
    congruent coefficients cannot both be strictly inside the half
    range, supporting odd-modulus uniqueness in Federer 4.2.26,
    p. 432. *)
Lemma nu_balanced_real_coefficient_strict (a : R) (k : int) :
  `|a| < c / 2 -> k != 0 -> `|a| < `|a - c * k%:~R|.
Proof.
move=> hA hk.
have hTri := nu_balanced_coefficient_triangle a hk.
have h2 : (0 : R) < 2 by rewrite ltr0n.
move: hA; rewrite ltr_pdivlMr // => hA.
lra.
Qed.
End NuRepresentativeBalance.
