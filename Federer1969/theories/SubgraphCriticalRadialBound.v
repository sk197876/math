(** Federer (1969), 4.5.15, p. 511. The radial Jacobian
    reduces the critical gradient power to a logarithmically
    integrable majorant on 0 < r < 1/(exp(1)-1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  SubgraphCriticalLogProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalRadialBound.
Variable R : realType.
Local Notation log := (@RealExponential.logarithm R).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation decay := (@subgraph_critical_log_decay R).

(** Source for [subgraph_critical_radial_gradient_bound]: the
    equality and inequality for the displayed radial gradient
    integral in Federer 4.5.15, p. 511. *)
Theorem subgraph_critical_radial_gradient_bound j (r : R) : 0 < r -> r < k ->
  r ^+ j * (decay r) ^+ j.+1 = r^-1 * (((r+1)*log (1+r^-1))^-1)^+j.+1 /\
  r ^+ j * (decay r) ^+ j.+1 <= r^-1 * ((-log r)^-1)^+j.+1.
Proof.
move=> hr hk.
have hr1 : r < 1 := lt_trans hk (andP (@subgraph_critical_log_radius_range R)).2.
have hi : 0 < r^-1 by rewrite invr_gt0.
have hL : 0 < 1+r^-1 := addr_gt0 ltr01 hi.
have hLog : 0 < -log r.
  by rewrite oppr_gt0 -(@real_logarithm_one R) ltNge (real_logarithm_order ltr01 hr) -ltNge.
have hArg : r^-1 <= 1+r^-1.
  have h := @lerD2r R (r^-1) 0 1.
  by rewrite -{1}(add0r r^-1) h ler01.
have hLogLe : -log r <= log (1+r^-1).
  rewrite -(@real_logarithm_inverse R r hr) (real_logarithm_order hi hL).
  exact hArg.
pose B := (r+1)*log (1+r^-1).
have hBig : -log r <= B.
  have hLog0 := ltW (lt_le_trans hLog hLogLe).
  have hR : 1 <= r+1 by rewrite -{1}(add0r (1:R)) lerD2r; exact: ltW hr.
  have h := ler_wpM2r hLog0 hR.
  rewrite mul1r in h.
  exact: le_trans hLogLe h.
have hB : 0 < B := lt_le_trans hLog hBig.
have eRadial : r ^+ j * (decay r) ^+ j.+1 = r^-1*(B^-1)^+j.+1.
  rewrite /decay -mulrA -/B invfM exprMn mulrA.
  have e : r^+j * (r^-1)^+j.+1 = r^-1.
    by rewrite exprSr mulrA -exprMn mulfV ?gt_eqF // expr1n mul1r.
  by rewrite e.
split; first exact eRadial.
rewrite eRadial.
have hInv : B^-1 <= (-log r)^-1.
  by rewrite lef_pV2 ?posrE ?hB ?hLog.
have hPow : (B^-1)^+j.+1 <= ((-log r)^-1)^+j.+1.
  have hB0 : 0 <= B^-1 by rewrite invr_ge0; exact: ltW hB.
  have hLog0 : 0 <= (-log r)^-1 by rewrite invr_ge0; exact: ltW hLog.
  exact: (lerXn2r j.+1 hB0 hLog0 hInv).
exact: (ler_wpM2l (ltW hi) hPow).
Qed.
End SubgraphCriticalRadialBound.
