(** OpenAI (2026), Propositions 7.4 and 8.3, blueprint ce:weights
    and in:bootstrap. The coarse bound for signed mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP.
From OpenAI2026aer Require Import RadialWeights MassLevels.
From Federer Require Import MeasureSubsetIntegral MeasurePushforward.
From OpenAI2026aer Require Import RadialKernel MassLinear MassExcess IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallMass.
Variables (R : realType) (X : choiceType) (nu H : set X -> \bar R).
Hypotheses (mn : is_measure nu) (mh : is_measure H).
Variables (m p : nat) (a r : R) (S : set X) (s : X -> R).
Local Notation f := (fun x => r^+2*(a*aer_phi p r (s x))).
Local Notation disk := [set x | s x < r^+2].
Local Notation ball := (S `&` disk).
Local Notation int mu g a0 := (is_measure_integral mu (real_total_integrand g) a0%:E).
Local Notation cut := (aer_restricted_real S f).
Hypotheses (pp : (0 < p)%N) (rp : 0 < r) (ap : 0 < a) (normal : a*r^+m = 1).

(** Source for [aer_ball_mass]: blueprint in:bootstrap,
    the bound on A before the inward comparison. Use the same
    normalisation for the mass and the reference volume. *)
Lemma aer_ball_mass (mu : set X -> \bar R) (Y : set X) (g : X -> R) (B M : R) :
  is_measure mu -> int mu g B -> (mu Y <= (M*r^+m)%:E)%E ->
  measure_almost_everywhere mu [set x | Y x -> 0 <= s x] ->
  (forall x, Y x -> g x = f x) -> (forall x, ~ Y x -> g x = 0) ->
  0 <= B <= M*r^+2.
Proof.
move=> mm gi mass good on off.
apply/andP; split.
- apply: (aer_real_integral_nonnegative mm gi).
  apply: (measure_almost_everywhere_mono mm _ good)=> x pos.
  change (0 <= g x); case: (pselect (Y x))=> yx; last by rewrite (off x yx).
  rewrite (on x yx).
  exact (mulr_ge0 (sqr_ge0 _) (mulr_ge0 (ltW ap) (andP (aer_phi_bounds p r (pos yx))).1)).
have cp := mulr_gt0 (exprn_gt0 2 rp) ap.
have bound : measure_almost_everywhere mu [set x | g x <= r^+2*a].
  apply: (measure_almost_everywhere_mono mm _ good)=> x pos.
  change (g x <= r^+2*a); case: (pselect (Y x))=> yx; last by rewrite (off x yx) ltW.
  rewrite (on x yx) mulrA.
  exact (ler_piMr (ltW cp) (andP (aer_phi_bounds p r (pos yx))).2).
have sub x : 0 < g x -> Y x.
  move=> pos; apply: contrapT=> out.
  by rewrite (off x out) ltxx in pos.
have step := aer_mass_upper_level mm cp gi bound sub mass.
have same : r^+2*a*(M*r^+m) = M*r^+2*(a*r^+m) by ring.
by rewrite same normal mulr1 in step.
Qed.

(** Source for [aer_signed_ball_mass]: blueprint in:bootstrap,
    initial growth estimate. The two mass bounds concern the same
    base ball. The signed mass is the difference of the integrals. *)
Theorem aer_signed_ball_mass (Q A M B : R) :
  0 <= Q -> (nu disk <= (M*r^+m)%:E)%E -> (H ball <= (B*r^+m)%:E)%E ->
  measure_almost_everywhere nu [set x | disk x -> 0 <= s x] ->
  (forall x, ball x -> 0 <= s x) -> aer_mass_excess S nu H Q f A ->
  `|A| <= (M+Q*B)*r^+2.
Proof.
move=> qp mass vol good pos [u [v [iu iv ->]]].
have outside x : ~ disk x -> f x = 0.
  move=> out; have high : r^+2 <= s x by rewrite leNgt; apply/negP.
  by rewrite (aer_phi_outside pp rp high) !mulr0.
have /andP[up ub] := aer_ball_mass mn iu mass good (fun _ _ => erefl) outside.
have ic := (@aer_restricted_integral R X S H f v).1 iv.
have ge : measure_almost_everywhere H [set x | ball x -> 0 <= s x].
  by apply: (measure_almost_everywhere_mono mh _ (measure_almost_everywhere_true mh))=> x _; exact: pos.
have on x : ball x -> cut x = f x.
  by move=> [sx _]; rewrite /aer_restricted_real (asboolT sx).
have off x : ~ ball x -> cut x = 0.
  rewrite /aer_restricted_real; case: asboolP=> // sx out; apply: outside=> hx.
  by apply: out; split.
have /andP[vp vb] := aer_ball_mass mh ic vol ge on off.
apply: (le_trans (ler_normD _ _)).
rewrite normrN (ger0_norm up) (ger0_norm (mulr_ge0 qp vp)) mulrDl -mulrA.
exact (lerD ub (ler_wpM2l qp vb)).
Qed.

End BallMass.
