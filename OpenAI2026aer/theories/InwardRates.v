(** OpenAI (2026), Section 8, blueprint in:new-variables.
    Constants in the passage to logarithmic scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealExponentialUP
  RealExponentialSealed RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import FrequencyBounds InwardBootstrap HeightScale ScaleError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRates.
Variable R : realType.
Local Notation exp := (@RealExponential.exponential R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m a J alpha B K F L : R) (A H E W dA dH : R -> R).
Local Notation r s := (exp (-s)).
Local Notation T := (aer_inward_log H).
Local Notation P s := (A s/H s).
Local Notation N := (fun s => E s/H s).
Local Notation w := (fun s => Num.sqrt (W s/H s)).
Local Notation v := (fun s => dA s/H s).
Local Notation h := (fun s => dH s/H s).
Local Notation g s := (((T s)^+20)^-1).
Local Notation eta C s := (C*exp (-(alpha/J*T s))).

(** Source for [aer_inward_rates]: blueprint in:new-variables,
    eq:in:smallness and eq:in:exponentialerror. Choose the constant
    once. The two collar errors and the relative height may depend
    on the scale. *)
Theorem aer_inward_rates :
  0 <= m -> 0 < J -> 0 < alpha <= 1 -> 0 < B -> 0 <= K -> 0 <= F ->
  (forall s, a <= s ->
    [ /\ 0 < H s, `|A s| <= L*(r s)^+2,
      D A s (-dA s), D H s (-dH s) &
      exists d e t : R,
        [ /\ 0 <= d <= 1, d <= B*r s, H s/(r s)^+2 <= B*d^+2,
          real_power d J <= B*(H s/(r s)^+2) &
          e+t <= K*real_power d alpha ] /\
        forall C y, L <= C -> e+t+F*d <= y ->
          aer_frequency_estimates m C (r s) (g s) y (P s) (N s) (w s) (v s) (h s) ]) ->
  exists C, aer_inward_estimates m C (alpha/J) a A H N w v h (fun s => eta C s).
Proof.
move=> m0 j0 alph b0 k0 f0 data.
pose M := B*B^+2.
pose Q := (K+F)*real_power B (alpha/J).
pose C := Num.max (Num.max 1 L) (Num.max (log M) Q).
have [c1 lc mc qc] : [ /\ 1 <= C, L <= C, log M <= C & Q <= C ].
  by split; rewrite /C !le_max lexx ?orbT.
have pos := lt_le_trans ltr01 c1.
exists C; constructor=> //.
- exact (divr_gt0 (andP alph).1 j0).
- by move=> s hs; have [h0 _ _ _ _] := data s hs.
- move=> s hs; have [_ mag _ _ _] := data s hs.
  exact (le_trans mag (ler_wpM2r (sqr_ge0 _) lc)).
- move=> s hs; have [h0 _ _ _ [d [e [t [[dd dr hi _ _] _]]]]] := data s hs.
  have r0 := real_exponential_positive laws (-s).
  have bound := aer_height_scale_upper r0 (ltW b0) (andP dd).1 dr hi.
  have mpos : 0 < M by rewrite /M mulr_gt0 ?exprn_gt0.
  exact (le_trans (lerB (lexx _) mc) (aer_height_scale_log h0 mpos bound)).
- move=> s _; rewrite lexx andbT.
  exact (mulr_ge0 (ltW pos) (ltW (real_exponential_positive laws _))).
- move=> s hs; have [h0 _ _ dh _] := data s hs.
  by rewrite mulNr divfK ?gt_eqF.
- move=> s hs; have [h0 _ da _ _] := data s hs.
  by rewrite mulNr divfK ?gt_eqF.
move=> s hs; have [h0 _ _ _ [d [e [t [[dd _ _ low bound] freq]]]]] := data s hs.
apply: (freq _ _ lc).
exact: (aer_scale_error h0 dd j0 alph k0 (ltW b0) f0 low bound qc).
Qed.

End InwardRates.
