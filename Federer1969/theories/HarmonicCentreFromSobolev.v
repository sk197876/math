(** Federer (1969), 5.2.5, p. 539. Use the corrected
    half-radius argument, Sobolev's inequality and the
    grouped factorial identity to obtain the original
    estimate at the centre. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealPower RealExponentialSealed EuclideanBallVolume
  SobolevTaylorConstants HarmonicCentreTaylorSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [harmonic_centre_from_sobolev]: the second
    inequality of Federer 5.2.5, p. 538, from the two sums
    on p. 539. The parameters a and F i are the L² norms
    already multiplied by their square-root factorials. *)
Theorem harmonic_centre_from_sobolev (R : realType) (m N q d : nat)
    (r C a u : R) (F G : nat -> R) :
  0 < r -> 1 <= C -> 0 <= a ->
  u <= \sum_(i < N.+1) (2*N%:R)*sobolev_taylor_coefficient m i r * G i ->
  (forall i, (i <= N)%N -> Num.sqrt (q`!%:R) * Num.sqrt (i`!%:R) * G i = F i) ->
  (forall i, (i <= N)%N -> F i <= ((C*((i+d)%N)%:R)/r)^+(i+d)*a) ->
  Num.sqrt (q`!%:R) * u <=
    ((2*N%:R)*(Num.sqrt (euclidean_unit_ball_volume R m))^-1) *
    real_power r (- (m%:R/2)-d%:R) * a *
    (C^+(N+d)*(((N+d)%N)%:R)^+(N+d)) * RealExponential.exponential 1.
Proof.
move=> hr hC ha hSob hIdentity hIteration.
pose alpha := euclidean_unit_ball_volume R m.
pose K := (2*N%:R)*(Num.sqrt alpha)^-1.
have hK : 0 <= K by rewrite /K !mulr_ge0 ?ler0n ?invr_ge0 ?sqrtr_ge0.
have hQ : 0 <= Num.sqrt (q`!%:R : R) := sqrtr_ge0 _.
have hFirst := ler_wpM2l hQ hSob.
rewrite mulr_sumr in hFirst.
apply: le_trans hFirst _.
apply: le_trans _ (@harmonic_centre_taylor_sum R m N d r C K a hr hC hK ha).
apply: ler_sum=> i _.
have hi : (i <= N)%N by rewrite -ltnS; exact: ltn_ord i.
have hFact : (0 < i`!%:R :> R) by rewrite ltr0n fact_gt0.
have hRoot : 0 < Num.sqrt (i`!%:R : R) by rewrite sqrtr_gt0.
have hInvRoot : ((i`!)%:R : R)^-1 * Num.sqrt (i`!%:R) = (Num.sqrt (i`!%:R))^-1.
  rewrite -{1}(sqr_sqrtr (ltW hFact)) expr2 invfM -mulrA.
  by rewrite (mulVf (lt0r_neq0 hRoot)) mulr1.
have hTerm : Num.sqrt (q`!%:R) * ((2*N%:R)*sobolev_taylor_coefficient m i r*G i) =
    K*((i`!)%:R)^-1*real_power r (i%:R-m%:R/2)*F i.
  rewrite -(hIdentity i hi) /sobolev_taylor_coefficient -/alpha
    (@sqrtrM R _ _ (ltW hFact)) /K invfM.
  transitivity ((2*N%:R)*(Num.sqrt alpha)^-1 * real_power r (i%:R-m%:R/2)*
      (Num.sqrt (q`!%:R)*G i)*(((i`!)%:R)^-1 * Num.sqrt (i`!%:R))); last ring.
  rewrite hInvRoot; ring.
rewrite hTerm.
have hInv0 : (0 <= ((i`!)%:R : R)^-1) by rewrite invr_ge0 ler0n.
pose W := K*((i`!)%:R)^-1*real_power r (i%:R-m%:R/2).
have hCoeff : 0 <= W := mulr_ge0 (mulr_ge0 hK hInv0)
  (@real_power_nonnegative R r (i%:R-m%:R/2)).
have hScaled := ler_wpM2l hCoeff (hIteration i hi).
have hRight : W*((C*((i+d)%N)%:R)/r)^+(i+d)*a =
    W*(((C*((i+d)%N)%:R)/r)^+(i+d)*a) by ring.
rewrite -/W hRight.
exact hScaled.
Qed.
