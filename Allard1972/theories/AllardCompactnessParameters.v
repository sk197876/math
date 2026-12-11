(** Allard (1972), beginning of the proof of 6.3, p. 457.
    Choose the least positive integer greater than the
    plane multiplicity, then choose the enlargement ratio
    close enough to one that the strict gap persists. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology normedtype lra.
From Allard Require Import AllardMonotonicityLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem allard_6_3_enlargement_parameters (R : realType) (k : nat) (d : R) :
  0 < d -> exists (nu : nat) (lambda : R),
    [ /\ (0 < nu)%N, (nu.-1%:R : R) <= d, d < (nu%:R : R),
      1 < lambda < 2 & lambda^+k.+2*d < (nu%:R : R) ].
Proof.
move=> d0.
have exists_integer : exists i : nat, d < (i%:R : R).
  exists (Num.bound d); exact: (archi_boundP (ltW d0)).
have [nu upper minimal] := ex_minnP exists_integer.
have nu0 : (0 < nu)%N.
  rewrite lt0n; apply/eqP=> nu_zero.
  rewrite nu_zero in upper; change (is_true (d < 0)) in upper.
  by move: upper; rewrite (lt_gtF d0).
have lower : (nu.-1%:R : R) <= d.
  rewrite leNgt; apply/negP=> smaller.
  have less : (nu.-1 < nu)%N by rewrite -{2}(prednK nu0) ltnSn.
  by move: (minimal nu.-1 smaller); rewrite leqNgt less.
pose m := k.+2.
pose M := (m%:R : R)*2^+m.-1.
have M0 : 0 <= M by rewrite /M mulr_ge0 ?ler0n ?exprn_ge0 ?ler0n.
have product0 := mulr_ge0 (ltW d0) M0.
have positive_den : 0 < d*M+1 by lra.
have positive_gap : 0 < (nu%:R : R)-d by rewrite subr_gt0.
pose e := Num.min (1/2) (((nu%:R : R)-d)/(d*M+1)/2).
have half0 : 0 < (1/2 : R) by rewrite divr_gt0 ?ltr01 ?ltr0n.
have epos : 0 < ((nu%:R : R)-d)/(d*M+1)/2.
  by rewrite !divr_gt0 ?positive_gap ?positive_den ?ltr0n.
have e0 : 0 < e by rewrite /e lt_min half0 epos.
have ehalf : e <= 1/2 by rewrite /e ge_min lexx.
have le_gap : e <= ((nu%:R : R)-d)/(d*M+1)/2 by rewrite /e ge_min lexx orbT.
pose lambda := 1+e.
have lambda12 : 1 < lambda < 2 by apply/andP; split; rewrite /lambda; lra.
have lambda0 : 0 <= lambda by apply: ltW; exact: lt_trans ltr01 (andP lambda12).1.
have lambda2 := ltW (andP lambda12).2.
have step := @allard_power_gap R lambda 1 m ler01 (ltW (andP lambda12).1).
have coefficient : (m%:R : R)*lambda^+m.-1 <= M.
  by apply: ler_wpM2l; first exact: ler0n; apply: lerXn2r; rewrite ?nnegrE.
have lambda_e : lambda-1 = e by rewrite /lambda addrC addKr.
rewrite expr1n lambda_e in step.
have power : lambda^+m-1 <= M*e := le_trans step (ler_wpM2r (ltW e0) coefficient).
have estimate := ler_wpM2l (ltW d0) power.
have gap := ler_wpM2r (ltW positive_den) (ler_wpM2r (ler0n R 2) le_gap).
have gapE : ((nu%:R : R)-d)/(d*M+1)/2*2*(d*M+1) = (nu%:R : R)-d.
  by rewrite divfK ?pnatr_eq0 // divfK ?gt_eqF.
rewrite gapE in gap.
exists nu, lambda; split=> //.
change (lambda^+m*d < (nu%:R : R)).
nra.
Qed.
