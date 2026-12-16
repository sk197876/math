(** OpenAI (2026), proof of Proposition 4.3.
    Choose a common threshold before considering any small node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.
From OpenAI2026aer Require Import SignedExcessRates SeparationBudget.

From Federer Require Import EuclideanBallVolume EuclideanLebesgueDimensions.
From OpenAI2026aer Require Import ContactGroupInteger ContactSmallPrice
  SeparationScale RateComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SmallThreshold.
Variables (R : realType) (m Q : nat).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation F := (@aer_signed_rate R).
Local Notation sep := (@aer_separation_scale R Q.-1).
Variables (A H t0 t1 D C : R).
Local Notation low := (A^-1*euclidean_unit_ball_volume R m).
Local Notation bound e := ((5:R)^+m*(A*(2*(H*e)))).
Local Notation D0 := (D*64^+m).

(** Source for [aer_contact_small_scales]: blueprint
    eq:ct:small-envelope, eq:ct:group-budget and
    eq:ct:child-parameter. The number C includes the energy
    term in addition to the cost of the scalar estimate. *)
Definition aer_contact_small_scales (T : R) :=
  forall r u, 0 < r -> 0 <= u -> u <= D*r^+m*E (-(2*sep T)) ->
    let h := r/64 in let e := u/h^+m in
    [ /\ e <= t0, 2*bound e < low &
      exists t, [ /\ t1 <= t <= T, C*u <= E (-t)*h^+m,
        E (-t)*h^+m <= (1+C)*(u+E (-T)*r^+m) &
        forall q, (0 < q < Q)%N -> E (-F q t) <= E (-((L T)^+3)) ] ].

(** Source for [aer_contact_small_threshold]: blueprint
    eq:ct:b-choice and eq:ct:child-parameter. First make
    the scalar exception smaller than half the volume, then
    impose the lower threshold for all smaller counts at once. *)
Theorem aer_contact_small_threshold :
    (1 < Q)%N -> 0 < A -> 0 <= H -> 0 < t0 -> 0 <= C ->
    exists T0, 1 < T0 /\ forall T, T0 <= T -> aer_contact_small_scales T.
Proof.
move=> qp ap hn tp cn.
have ip : 0 < A^-1 by rewrite invr_gt0.
have lp : 0 < low := mulr_gt0 ip (euclidean_unit_ball_volumeE R m).2.
have [delta [dp tiny]] := @aer_contact_group_threshold R m A H t0 low ap hn tp lp.
pose B := Num.max (C*D0) (Num.max (D0/delta) (2*t1)).
have pos : (0 < Q.-1)%N by rewrite -ltnS prednK //; exact (ltn_trans (ltac:(by []) : (0 < 1)%N) qp).
have [T0 [large choice0]] := @aer_group_uniform_rate R Q.-1 B pos.
exists T0; split=> // T tt r u rp un size.
have [lo l1 /andP[high bt] _ rate0] := choice0 T tt.
have long := le_trans (ler_eXnr (ltac:(by []) : (0 < 201)%N) l1) high.
have bp := le_trans (le_trans ler01 l1) long.
have bound0 := le_trans lo long.
rewrite /B !ge_max in bound0.
have /andP[cd /andP[dd below]] := bound0.
have sm := @aer_contact_small_density R m r D delta (sep T) u rp dp bp dd size.
have hp : 0 < r/64 by lra.
have ep := divr_ge0 un (ltW (exprn_gt0 m hp)).
have [et gap] := tiny _ (introT andP (conj ep sm)).
split=> //.
have half : sep T/2 <= T by lra.
have [t [/andP[ltb upper] cp top]] := @aer_contact_small_parameter R m r D C
  (sep T) T u rp cn bp half cd un size.
exists t; split=> //.
- by apply/andP; split=> //; lra.
move=> q /andP[_ qQ]; apply: (rate0 q t _ ltb).
by rewrite -ltnS prednK //; exact (ltn_trans (ltac:(by []) : (0 < 1)%N) qp).
Qed.

(** Source for [aer_contact_small_physical]: blueprint
    eq:ct:child-parameter and eq:sx:signed:physical. Keep
    the original bound on height and reduce only the radius. *)
Lemma aer_contact_small_physical (k kappa b h l t T : R) :
    0 <= kappa -> h <= l -> t <= T ->
    (k = 0 \/ l+b <= E (-(kappa*T))) ->
    k = 0 \/ h+b <= E (-(kappa*t)).
Proof.
move=> kn hl up [zero|physical]; first by left.
right; apply: (le_trans (le_trans (lerD hl (lexx _)) physical)).
by rewrite real_exponential_order lerN2; exact (ler_wpM2l kn up).
Qed.
End SmallThreshold.
