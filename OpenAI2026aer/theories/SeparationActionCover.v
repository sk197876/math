(** OpenAI (2026), Proposition 4.3. The signed estimate on all
    Gaussian cells of an interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import RealPowerContinuity RealPowerHalfNatural.
From OpenAI2026aer Require Import GaussianRadius GaussianKernel
  InwardSignedWeight InwardProduct InwardCover InwardTent SeparationCell SeparationCover.
From Federer Require Import RealMetricBackground CompactSupportFunctionUP.
From OpenAI2026aer Require Import GaussianTail GaussianProbes GaussianCutoff
  ContactAction SeparationAction NearHitKernel.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationActionCover.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation V := [the metricType R of X].
Variables (x : X) (s t l L : R).
Local Notation G := (@aer_gaussian R V x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation K := ((4*(L+1))^+m).
Local Notation A := (4+8*K).
Local Notation c := (E 1*(1+A+1)).
Local Notation hit := (@aer_inward_hit R m (L* l)).
Hypotheses (sp : 0 < s) (lp : 0 < l) (t1 : 1 <= t) (large : 1 <= L)
  (small : L* l*(1+t) <= s).

Local Notation line := (real_line_metric R).
Local Notation tail := (@aer_gaussian_tail R m (t*s) s).
Variables (I : (X -> R) -> R) (b : R).
Hypothesis act : @aer_contact_action R V setT I b.
Variables (f : X -> line) (p : R) (budget : X -> R).
Hypotheses (cf : continuous f) (fr : forall y, 0 <= f y <= 1)
  (on : forall y, mdist x y <= t*s -> f y = 1).

(** Source for [aer_cell_prefactor_positive]: blueprint
    eq:ct:gaussian-cells. The constant depends only on the
    dimension and the fixed enlargement. *)
Lemma aer_cell_prefactor_positive : 0 < c.
Proof.
have ln := le_trans ler01 large.
have kn := exprn_ge0 m (mulr_ge0 (ler0n R 4) (addr_ge0 ln ler01)).
apply: (mulr_gt0 (real_exponential_positive laws 1)).
by lra.
Qed.

(** Source for [aer_cell_action_cover]: blueprint
    eq:ct:gaussian-cells and eq:ct:child-contact-bound. The
    estimate is stated for an arbitrary budget on the balls
    so it applies to the positive variation as well. *)
Theorem aer_cell_action_cover :
  (forall z, mdist x z <= t*s -> forall w, aer_inward_signed_weight z l w ->
     I w <= p*budget z) ->
  exists (k : nat) (z : 'I_k -> X),
    [ /\ (forall i, mdist x (z i) <= t*s),
      (forall y, \sum_i hit (z i) y <= K) &
      I (aer_local_gaussian x s f) <=
        p*c*(\sum_i G (z i)*budget (z i)) + b*tail ].
Proof.
move=> high.
have [k [z [w [centres count test le eqn]]]] :=
  @aer_contact_cell_partition R m x s t l L sp lp t1 large small.
exists k,z; split=> //.
pose a := fun i => c*G (z i).
pose P := fun y => \sum_i a i*w i y.
have an i := mulr_ge0 (ltW aer_cell_prefactor_positive)
  (ltW (aer_gaussian_positive x m sp (z i))).
have cw i : continuous (w i : X -> line).
  apply: (@aer_inward_lipschitz_continuous R V _ l 1 lp ltr01)=> u v.
  by rewrite mul1r; exact (aer_inward_signed_lipschitz (test i) u v).
have cont : continuous (aer_local_gaussian x s f : X -> line).
  move=> y; exact (@continuousM R X f G y (@cf y)
    (@aer_gaussian_kernel_continuous R m x s y)).
have tn := ltW (aer_gaussian_tail_positive m (t*s) sp).
have err y : `|aer_local_gaussian x s f y-P y| <= tail.
  case: (leP (mdist x y) (t*s))=> dist.
  - by rewrite /aer_local_gaussian (@on y dist) /P /a (@eqn y dist) mul1r subrr normr0.
  have g0 := ltW (aer_gaussian_positive x m sp y).
  have bd := aer_gaussian_kernel_tail m sp (mulr_ge0 (le_trans ler01 t1) (ltW sp))
    (ltW dist).
  have ps : 0 <= P y.
    apply: sumr_ge0=> i _; exact (mulr_ge0 (an i) (andP (aer_inward_signed_range (test i) y)).1).
  have up : P y <= G y := le y.
  have [fy y1] := andP (fr y).
  have floor := mulr_ge0 fy g0; have cap := ler_piMl g0 y1.
  by rewrite /aer_local_gaussian ler_norml; apply/andP; split; lra.
have total := @aer_cell_action R V I b act k w a (fun i => budget (z i)) cw
  (aer_local_gaussian x s f) p tail cont tn err an
  (fun i => high _ (centres i) _ (test i)).
rewrite -mulrA [c*_]mulr_sumr.
by under eq_bigr do rewrite mulrA.
Qed.
End SeparationActionCover.
