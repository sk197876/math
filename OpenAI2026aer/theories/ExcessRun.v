(** OpenAI (2026), Lemma 5.2. The envelope up to the first terminal level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessTruncate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRun.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a b T a0 K r C : R) (A W : line -> line).
Local Notation level I := (fun t => 2*t-L (I t)).
Local Notation floor := (fun t => E (2*t-T/2)).
Local Notation path := (fun u t => a <= t <= u).
Local Notation factor := (fun t u => E (K*(u-t))).

(** Source for [aer_excess_run]: blueprint eq:ex:future
    and eq:ex:dilations. The path begins at the threshold
    scale. Store the future estimates up to the original
    upper endpoint, even after truncating at e. *)
Record aer_excess_run (e : R) (I : line -> line) : Prop := {
  aer_excess_run_time : a < e <= b;
  aer_excess_run_value : 0 < I e;
  aer_excess_run_envelope : aer_excess_envelope a e K (I e) A I;
  aer_excess_run_start : level I a <= a0+L C;
  aer_excess_run_end : level I e = T/2;
  aer_excess_run_levels : forall t, path e t -> a0 <= level I t <= T/2;
  aer_excess_run_room : forall t, path e t -> t+r < b;
  aer_excess_run_future : forall t, path e t ->
    forall u, t <= u <= b -> W u <= factor t u*(C*I t)
}.

Variable h : R.
Local Notation upper := (fun t => E (2*t-a0)).
Hypotheses (ab : a <= b) (k2 : 2 <= K) (hp : 0 < h) (c1 : 1 <= C)
  (start : a0+L C < T/2) (small : a0 <= T/2)
  (top : h <= floor b) (final : A b <= h)
  (ca : forall t, path b t -> {for t, continuous A})
  (cw : forall t, path b t -> {for t, continuous W})
  (aw : forall t, path b t -> A t <= W t)
  (size : forall t, path b t -> W t <= upper t)
  (hit : W a = upper a)
  (space : forall I, aer_excess_envelope a b K h A I ->
    forall t, path b t -> floor t <= I t -> t+r < b)
  (pay : forall t, path b t -> floor t <= W t ->
    (forall u, t <= u <= b -> W u <= factor t u * W t) -> W t <= C*A t).

(** Source for [aer_excess_run_exists]: blueprint eq:ex:future,
    eq:ex:dilations and eq:ex:maximiser-bounds. Use the
    threshold at the first time and the envelope afterwards. *)
Theorem aer_excess_run_exists : exists e I, aer_excess_run e I.
Proof.
have [I env] := @aer_excess_envelope_exists R a b K h A ab ca.
have cp := lt_le_trans ltr01 c1.
have ia : path b a by rewrite lexx ab.
have paid t := @aer_excess_dilations R a b K h A T C I W env k2 hp c1 cw pay t.
have first : floor a <= W a by rewrite hit real_exponential_order; move: small; lra.
have begin0 := paid a ia (or_introl first) a ia.
rewrite hit subrr mulr0 (real_exponential_zero laws) mul1r in begin0.
have early := @aer_excess_level_start R a b K h A a0 I env hp C ab cp begin0.
have [e [time last keep]] := @aer_excess_level_stop R a b K h A T I
  env hp ab (le_lt_trans early start) top final.
have [ae eb] := andP time.
have ie := introT andP (conj (ltW ae) eb).
have inc t (it : path e t) : path b t :=
  introT andP (conj (andP it).1 (le_trans (andP it).2 eb)).
exists e,I; constructor.
- exact time.
- exact (aer_excess_envelope_positive env hp ie).
- exact (aer_excess_truncate env ie).
- exact early.
- exact last.
- move=> t it; have it0 := inc _ it.
  apply/andP; split.
  + apply: (@aer_excess_level_bounds R a b K h A a0 I env k2 hp t it0).
    * apply: (le_trans top); rewrite real_exponential_order; move: small; lra.
    move=> u iu; exact (le_trans (@aw _ iu) (@size _ iu)).
  have ip := aer_excess_envelope_positive env hp it0.
  have le := keep _ it.
  rewrite -(real_logarithm_order (real_exponential_positive laws _) ip)
    (real_logarithm_exponential laws) in le.
  by lra.
- move=> t it; exact (@space I env t (inc _ it) (keep _ it)).
move=> t it; exact (paid t (inc _ it) (or_intror (keep _ it))).
Qed.
End ExcessRun.
