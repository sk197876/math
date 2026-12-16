(** OpenAI (2026), Section 8, blueprint in:new-variables,
    eq:in:weightcomparison. The two radial weights. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness InnerProductUP InnerProductLaws Bilinear
  FiniteCoordinates InnerCauchy.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors.
From OpenAI2026aer Require Import RadialProjection IntegralCauchy
  RadialKernel RadialWeights TiltBlock.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightIdentity.
Variable R : realType.

(** Source for [aer_radial_weight_identity]: blueprint in:new-variables,
    eq:in:variables. The identity includes the boundary of the ball. *)
Lemma aer_radial_weight_identity (p : nat) (r t : R) :
  (2 <= p)%N -> 0 < r ->
  aer_psi p r t*r^+2 = 2 * p%:R*aer_phi p r t*r^+2 + aer_psi p r t * t.
Proof.
move=> p2 r0.
case: (leP (r^+2) t)=> [high|low].
- by rewrite (aer_psi_outside p2 r0 high)
    (aer_phi_outside (leq_trans (erefl true : (1 <= 2)%N) p2) r0 high) mulr0 !mul0r addr0.
have r2 := exprn_gt0 2 r0.
have pos : 0 <= 1-t/r^+2 by rewrite subr_ge0 ler_pdivrMr // mul1r ltW.
have eqn : (1-t/r^+2)*r^+2 = r^+2-t by rewrite mulrBl mul1r divfK ?gt_eqF.
case: p p2=> [|p] //= _.
rewrite /aer_psi /aer_phi /aer_radial_kernel (max_r pos) /= (exprSr _ p).
by rewrite [2 * _ * (_ * _)]mulrA -[_ * (1-_) * _]mulrA eqn; ring.
Qed.
(** Source for [aer_phi_le_psi]: blueprint in:new-variables,
    eq:in:weightcomparison. *)
Lemma aer_phi_le_psi (p : nat) (r t : R) :
  (0 < p)%N -> 0 <= t -> aer_phi p r t <= aer_psi p r t.
Proof.
case: p=> [|p] // _ t0.
have lo := (andP (aer_phi_bounds p r t0)).1.
have hi : Num.max 0 (1-t/r^+2) <= 1.
  rewrite ge_max ler01 /=; have := divr_ge0 t0 (sqr_ge0 r); lra.
have cp : (1:R) <= 2 * p.+1%:R by rewrite -natrM ler1n.
rewrite /aer_psi /aer_phi /aer_radial_kernel /= (exprS _ p).
exact: (ler_wpM2r lo (le_trans hi cp)).
Qed.

Variables (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).

(** Source for [aer_factor_defect]: blueprint in:new-variables,
    eq:in:weightcomparison. At a point of the central fibre we
    may take v equal to zero. *)
Lemma aer_factor_defect (T : G) (v : V) :
  v = 0 \/ 1 <= 4 * (N v)^+2 ->
  1-aer_radial_factor T v <= 4*aer_radial_defect T v.
Proof.
rewrite /aer_radial_factor subKr.
have nonneg := (andP (aer_radial_defect_bounds T v)).1.
case=> [zero|large].
- by rewrite [in N v]zero inner_norm0 expr0n /= invr0 mulr0 mulr_ge0 ?ler0n.
have pos : 0 < (N v)^+2 by lra.
rewrite ler_pdivrMr //.
by rewrite mulrAC -[leLHS]mul1r ler_wpM2r.
Qed.
(** Source for [aer_defect_weights]: blueprint in:new-variables,
    eq:in:weightcomparison. Multiply the identity for the weights
    by the missing fraction of the height. *)
Lemma aer_defect_weights (p : nat) (r t h b e d z : R) :
  (2 <= p)%N -> 0 < r -> 0 <= t -> h <= 1 ->
  1-h <= e -> 1-h <= 4*b -> (t < r^+2 -> z <= d^+2*r^+2) ->
  aer_phi p r t*z*(1-h) <= d^+2*(r^+2*aer_phi p r t*e) /\
  aer_psi p r t*z*(1-h) <= d^+2*(2 * p%:R*(r^+2*aer_phi p r t*e) +
     4*(aer_psi p r t * t*b)).
Proof.
move=> p2 r0 t0 h1 tilt radial bound.
have /andP[f0 _] := aer_phi_bounds p r t0.
have /andP[g0 _] := aer_psi_bounds p r t0.
have w0 : 0 <= 1-h by rewrite subr_ge0.
case: (leP (r^+2) t)=> [high|low].
- have p0 := leq_trans (erefl true : (1 <= 2)%N) p2.
  by rewrite (aer_psi_outside p2 r0 high) (aer_phi_outside p0 r0 high)
    !mul0r !mulr0 !mul0r !mulr0 addr0 mulr0 lexx.
have f := ler_wpM2r w0 (ler_wpM2l f0 (bound low)).
have g := ler_wpM2r w0 (ler_wpM2l g0 (bound low)).
have fe := ler_wpM2l (mulr_ge0 (sqr_ge0 r) f0) tilt.
split.
- apply: (le_trans f); apply: (le_trans _ (ler_wpM2l (sqr_ge0 d) fe)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans g).
rewrite mulrCA -[d^+2 * _ * _]mulrA ler_wpM2l ?sqr_ge0 // (aer_radial_weight_identity t p2 r0) mulrDl.
apply: lerD.
- apply: (le_trans _ (ler_wpM2l (mulr_ge0 (ler0n R 2) (ler0n R p)) fe)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans (ler_wpM2l (mulr_ge0 g0 t0) radial)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_pointwise_weights]: blueprint in:new-variables,
    eq:in:weightcomparison. The common nonnegative factor a
    includes the normalisation of the integrals. *)
Theorem aer_pointwise_weights (p : nat) (r t h b e d z a : R) :
  (2 <= p)%N -> 0 < r -> 0 <= t -> 0 <= z -> 0 <= a ->
  0 <= h <= 1 -> 1-h <= e -> 1-h <= 4*b ->
  (t < r^+2 -> z <= d^+2*r^+2) ->
  a*aer_phi p r t*z <= a*aer_psi p r t*z*h + d^+2*(r^+2*(a*aer_phi p r t*e)) /\
  a*aer_psi p r t*z <= a*aer_psi p r t*z*h +
    d^+2*(2 * p%:R*(r^+2*(a*aer_phi p r t*e)) + 4*(a*aer_psi p r t * t*b)).
Proof.
move=> p2 r0 t0 z0 a0 /andP[h0 h1] he hb ht.
have [f g] := aer_defect_weights p2 r0 t0 h1 he hb ht.
have p0 := leq_trans (erefl true : (1 <= 2)%N) p2.
have bound := ler_wpM2r h0 (ler_wpM2r z0 (aer_phi_le_psi r p0 t0)).
split.
- have le := ler_wpM2l a0 (lerD bound f).
  apply: (le_trans _ (le_trans le _));
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have le := ler_wpM2l a0 (lerD (lexx (aer_psi p r t*z*h)) g).
apply: (le_trans _ (le_trans le _));
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End WeightIdentity.
