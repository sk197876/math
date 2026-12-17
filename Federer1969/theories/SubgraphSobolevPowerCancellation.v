(** Federer (1969), 4.5.15, p. 510. Apply the exponent
    identity to the two factors from Hölder's inequality and
    cancel the common positive power of the function integral. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealPower RealPowerDivision RealPowerSuccessor
  SubgraphSobolevPowerExponents.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [subgraph_sobolev_power_cancellation]: the last
    cancellation in the first displayed derivation of Federer
    4.5.15, p. 510. The zero-integral case uses the zero norm. *)
Lemma subgraph_sobolev_power_cancellation (R : realType) (n p c M G : R) :
  1 < p -> p < n -> 0 <= c -> 0 <= M -> 0 <= G ->
  let beta := n/(n-1) in
  let eta := n * p / (n-p) in
  let q := p/(p-1) in
  real_power M beta^-1 <= c*real_power M q^-1*real_power G p^-1 ->
  real_power M eta^-1 <= c*real_power G p^-1.
Proof.
move=> hp hn hc hM hG beta eta q hBound.
have [_ [hEta [_ [_ [_ [_ [_ he]]]]]]] := @subgraph_sobolev_power_exponents R n p hp hn.
case: (eqVneq M 0)=> [h0|hNe].
  by rewrite h0 real_power_zero_base ?invr_neq0 ?gt_eqF // mulr_ge0 // real_power_nonnegative.
have hPos : 0 < M by rewrite lt_neqAle eq_sym hNe hM.
have hQ : 0 < real_power M q^-1 := real_power_strictly_positive _ hPos.
have ee : eta^-1+q^-1=beta^-1 by rewrite -he subrK.
rewrite -(ler_pM2r hQ).
rewrite -real_power_add_exponents_positive // ee.
by rewrite -mulrA [real_power G p^-1*real_power M q^-1]mulrC mulrA.
Qed.

(** Source for [subgraph_sobolev_sharp_coefficient]: the factor
    from 4.5.9(31) multiplied by eta/beta gives the coefficient
    in Federer 4.5.15, p. 510. *)
Lemma subgraph_sobolev_sharp_coefficient (R : realType) (n p A : R) :
  1 < p -> p < n ->
  let beta := n/(n-1) in
  let eta := n * p / (n-p) in
  n^-1 * real_power A (-n^-1) * (eta/beta) =
    real_power A (-n^-1) * p * (n-1) / (n*(n-p)).
Proof.
move=> hp hn beta eta.
have hn0 : 0 < n := lt_trans ltr01 (lt_trans hp hn).
have hn1 : 0 < n-1 by rewrite subr_gt0; exact: lt_trans hp hn.
have hpN : 0 < n-p by rewrite subr_gt0.
rewrite /beta /eta.
field; by repeat split; rewrite ?gt_eqF.
Qed.
