(** MK2, Lemma 7.6. Use the same smallness threshold for
    equality with the area integrand and the Schauder estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Theorem mk2_7_6_approximation_threshold (R : realType) (eta eta0 C : R) :
  0 < eta -> 0 < eta0 -> 1 <= C ->
  exists kappa : R, 0 < kappa <= eta /\
    forall lambda : R, lambda <= kappa ->
      C*lambda <= eta /\ C*lambda <= eta0.
Proof.
move=> he h0 hC.
have hCp : 0 < C := lt_le_trans ltr01 hC.
pose e := Num.min eta eta0.
have he0 : 0 < e by rewrite /e lt_min he h0.
have he1 : e <= eta by rewrite /e ge_min lexx.
have he2 : e <= eta0 by rewrite /e ge_min lexx orbT.
exists (e/C); split.
- apply/andP; split; first exact: divr_gt0 he0 hCp.
  rewrite ler_pdivrMr //.
  apply: le_trans he1 _.
  have h := ler_wpM2l (ltW he) hC.
  by rewrite mulr1 in h.
move=> lambda hL.
have h := ler_wpM2l (ltW hCp) hL.
rewrite [C*(e/C)]mulrC divfK ?gt_eqF // in h.
exact (conj (le_trans h he1) (le_trans h he2)).
Qed.
