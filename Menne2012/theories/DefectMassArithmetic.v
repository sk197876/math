(** Menne (2012), proof of Lemma 5.7(7), pp. 31–32.
    Record the numerical consequences of the coarea estimates
    with the coefficient 1 - m epsilon^2. The large-bad-mass
    case uses the whole cylinder. The small-bad-mass case uses
    the fivefold covering bound and the estimate on D. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DefectMassArithmetic.
Variables (R : realType) (m Q : nat).
Local Notation q := (Q%:R : R).
Local Notation fivefold := ((5 : R)^+m).
Local Notation Gamma := (3 + 2*q + (12*q+6)*fivefold).

Lemma menne_defect_large_bad_mass
    (volume bad cylinder base_defect defect coefficient : R) :
  0 <= bad -> 0 <= cylinder -> 1/2 <= coefficient ->
  volume <= 4*bad -> base_defect <= volume -> defect <= cylinder ->
  coefficient*cylinder <= bad + q*volume ->
  base_defect + defect <= Gamma*bad.
Proof.
move=> bad_nonnegative cylinder_nonnegative coef volume_bound base_bound
  defect_bound coarea.
have mass_twice : cylinder <= 2*(bad+q*volume).
  have h := le_trans (ler_wpM2r cylinder_nonnegative coef) coarea.
  lra.
have hq : 0 <= q by rewrite ler0n.
have bound : base_defect + defect <= (8*q+6)*bad by nra.
apply: le_trans bound _; apply: ler_wpM2r=> //.
have h5 : 1 <= fivefold by apply: exprn_ege1; rewrite ler1n.
have positive_coefficient : 0 < 12*q+6 by nra.
have h := ler_wpM2l (ltW positive_coefficient) h5.
nra.
Qed.

Lemma menne_positive_full_fibre_volume (volume full short bad : R) :
  0 < volume -> 0 <= full -> 0 <= short -> full+short = volume ->
  bad <= volume/4 ->
  (q-1/2)*volume <= bad + q*full + (q-1)*short ->
  short <= 4*full /\ 0 < full.
Proof. move=> hv hf hs e hbad h; split; nra. Qed.

Lemma menne_shifted_ball_volume_bound (volume full short bad : R) :
  full+short = volume -> full <= short/2 ->
  (q-1/2)*volume <= bad + q*full + (q-1)*short ->
  volume <= 6*bad.
Proof. move=> e ratio lower; nra. Qed.

Lemma menne_defect_small_bad_mass (bad base_defect defect coefficient : R) :
  0 <= defect -> 1/2 <= coefficient ->
  base_defect <= (1+6*fivefold)*bad ->
  coefficient*defect <= bad + q*base_defect ->
  base_defect + defect <= Gamma*bad.
Proof.
move=> defect_nonnegative coef base_bound coarea.
have hq : 0 <= q by rewrite ler0n.
have h := le_trans (ler_wpM2r defect_nonnegative coef) coarea.
have hb := ler_wpM2l hq base_bound.
nra.
Qed.

End DefectMassArithmetic.
