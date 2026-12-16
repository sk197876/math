(** OpenAI (2026), Lemma 5.2. The regularity of the path. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessGrowthRate ExcessGrowthPay ExcessRun
  ExcessBank ExcessRatio.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRegularTime.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables K C L0 : R.
Local Notation B := (5*C*E (2*K)*L0).
Local Notation M := (2+K+(L0+1)).

(** Source for [aer_excess_regular_constant]: blueprint
    eq:ex:derivatives. The same constant will bound
    the level speed and the speed of the ratio. *)
Definition aer_excess_regular_constant := M+(B+B*M).

Hypotheses (k2 : 2 <= K) (cn : 0 <= C) (l1 : 1 <= L0).

Local Lemma excess_regular_constants :
    [ /\ 1 <= M, 0 <= B, 1 <= aer_excess_regular_constant,
      M <= aer_excess_regular_constant & B+B*M <= aer_excess_regular_constant ].
Proof.
have pos := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 5) cn)
  (ltW (real_exponential_positive laws (2*K)))) (le_trans ler01 l1).
have high : 1 <= M by move: k2 l1; lra.
by have := mulr_ge0 pos (le_trans ler01 high); rewrite /aer_excess_regular_constant;
  split; lra.
Qed.

(** Source for [aer_excess_regular_positive]: blueprint eq:ex:derivatives. *)
Lemma aer_excess_regular_positive : 1 <= aer_excess_regular_constant.
Proof. by have [_ _ le _ _] := excess_regular_constants. Qed.

Variables (u a b e T a0 r Q h : R) (A W I : line -> line)
  (Z dA f g D Y H J : R -> R).
Local Notation path := (fun t => a <= t <= e).
Local Notation level := (fun t => 2*t-L (I t)).
Hypotheses (tn : 0 <= T) (r2 : 2 <= r) (ua : u <= a)
  (run : @aer_excess_run R a b T a0 K r L0 A W e I)
  (bank : @aer_excess_balance R u b Q A Z dA f D Y H J)
  (rate : @aer_excess_rate_law R a b T C W f g)
  (hn : 0 <= h) (small : h*(L0+1) <= 1)
  (pay : forall t, path t -> J t <= h/4*(W t+E (2*t-T)))
  (charge : forall t, path t -> D t <= W t).

Local Lemma excess_regular_time t : path t -> u <= t <= b.
Proof.
move=> /andP[at0 te]; apply/andP; split; first exact (le_trans ua at0).
exact (le_trans te (andP (aer_excess_run_time run)).2).
Qed.

(** Source for [aer_excess_regular_value]: blueprint eq:ex:dilations. *)
Lemma aer_excess_regular_value t :
    path t -> [ /\ 0 < I t, I t = E (2*t-level t), E (2*t-T/2) <= I t &
      W t <= L0*I t ].
Proof.
move=> it.
have ip := aer_excess_envelope_positive (aer_excess_run_envelope run)
  (aer_excess_run_value run) it.
have eqn : I t = E (2*t-level t).
  by rewrite subKr (real_exponential_logarithm laws ip).
split=> //.
- by rewrite [leRHS]eqn real_exponential_order lerD2l lerN2 (andP (aer_excess_run_levels run it)).2.
have up := aer_excess_run_future run it
  (introT andP (conj (lexx t) (andP (excess_regular_time it)).2)).
by rewrite subrr mulr0 (real_exponential_zero laws) mul1r in up.
Qed.

(** Source for [aer_excess_regular_reserve]: blueprint eq:ex:bank.
    The background set aside in the signed source
    costs at most one quarter of the envelope. *)
Lemma aer_excess_regular_reserve t : path t -> J t <= I t/4.
Proof.
move=> it.
have [ip _ large high] := aer_excess_regular_value it.
have le : E (2*t-T) <= I t.
  by apply: (le_trans _ large); rewrite real_exponential_order; move: tn; lra.
have step := le_trans (@pay _ it)
  (ler_wpM2l (divr_ge0 hn (ler0n R 4)) (lerD high le)).
have bd := ler_wpM2r (ltW ip) small.
rewrite mul1r -mulrA mulrDl mul1r in bd.
by nra.
Qed.

Local Lemma excess_regular_lower t : path t -> -(L0+1)*I t <= dA t.
Proof.
move=> it; have iu := excess_regular_time it.
have [ip _ _ high] := aer_excess_regular_value it.
have low := le_trans (@charge _ it) high.
have [zn za] := andP (aer_excess_balance_order bank iu).
have [_ _ der] := aer_excess_balance_slope bank iu.
have cost := aer_excess_regular_reserve it.
by rewrite mulNr mulrDl mul1r; lra.
Qed.

Local Lemma excess_regular_speed x y :
    path x -> path y ->
    `|level x-level y| <= M* `|x-y| /\ `|L (I x)-L (I y)| <= M* `|x-y|.
Proof.
have kn : 0 <= K by move: k2; lra.
have pos : 0 <= L0+1 by move: l1; lra.
exact (@aer_excess_envelope_speed R a e K (I e) A I
  (aer_excess_run_envelope run) (L0+1) dA kn (aer_excess_run_value run) pos
  (fun t it => aer_excess_balance_first bank (excess_regular_time it))
  excess_regular_lower x y).
Qed.

(** Source for [aer_excess_regular_rate]: blueprint eq:ex:derivatives. *)
Lemma aer_excess_regular_rate t :
    path t -> [ /\ diff f t (g t), `|f t| <= B*I t & `|g t| <= B*I t ].
Proof.
move=> it.
have [ip _ large _] := aer_excess_regular_value it.
have low := le_trans large (ler_peMl (ltW ip) l1).
have room : t+2 <= b by have := aer_excess_run_room run it; move: r2; lra.
have it0 : t <= t <= t+1 by apply/andP; split; lra.
rewrite -[B*I t]mulrA.
exact (@aer_excess_controlled_rate R a b T K C W f g tn k2 cn rate
  t t _ (andP it).1 room low (@aer_excess_run_future R a b T a0 K r L0
    A W e I run t it) it0).
Qed.

(** Source for [aer_excess_regular_time]: blueprint eq:ex:derivatives
    and eq:pk:regular-path. Smooth supports of the
    envelope suffice at a reset. *)
Theorem aer_excess_regular_time t v :
    path t -> path v ->
    `|level t-level v| <= aer_excess_regular_constant* `|t-v| /\
    `|f t/I t-f v/I v| <= aer_excess_regular_constant* `|t-v|.
Proof.
move=> it iv.
have [_ bn _ ub vb] := excess_regular_constants.
split; first exact (le_trans (excess_regular_speed it iv).1
  (ler_wpM2r (normr_ge0 _) ub)).
have inc x y (ix : path x) (iy : path y) (xy : x <= y) :
    `|f y/I y-f x/I x| <= aer_excess_regular_constant* `|y-x|.
  have sub z (iz : x <= z <= y) : path z :=
    introT andP (conj (le_trans (andP ix).1 (andP iz).1)
      (le_trans (andP iz).2 (andP iy).2)).
  have data z (iz : x <= z <= y) := aer_excess_regular_rate (sub z iz).
  have pos : 0 <= y-x by rewrite subr_ge0.
  rewrite (ger0_norm pos); apply: (le_trans _ (ler_wpM2r pos vb)).
  apply: (@aer_excess_ratio_lipschitz R x y B M I f g xy bn
    (fun z iz => aer_excess_envelope_positive (aer_excess_run_envelope run)
      (aer_excess_run_value run) (sub z iz))
    (fun z iz => aer_excess_continuous (aer_excess_run_envelope run) (sub z iz))).
  - move=> p q ip iq pq.
    have pos0 : 0 <= q-p by rewrite subr_ge0.
    by have := (excess_regular_speed (sub q iq) (sub p ip)).2;
      rewrite (ger0_norm pos0).
  - by move=> z iz; have [d _ _] := data z iz.
  - by move=> z iz; have [_ le _] := data z iz.
  by move=> z iz; have [_ _ le] := data z iz.
case: (leP v t)=> vt; first exact (inc v t iv it vt).
by rewrite distrC [`|t-v|]distrC; exact (inc t v it iv (ltW vt)).
Qed.
End ExcessRegularTime.
