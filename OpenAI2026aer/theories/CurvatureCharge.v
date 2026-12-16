(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Comparison with the height integral using the order in Proposition 7.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP.
From OpenAI2026aer Require Import RadialWeights MassLevels.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import RadialKernel PayingWeights InwardBall.
From Federer Require Import SummableRealArithmetic.
From OpenAI2026aer Require Import CurvatureBall CurvaturePower IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurvatureCharge.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (m p : nat) (a r : R) (t z : X -> R).
Local Notation E := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Variable base : X -> E.
Local Notation phi x := (a*aer_phi p r (t x)).
Local Notation f := (fun x => phi x*(z x)^+2).
Local Notation int a0 := (is_measure_integral mu (real_total_integrand f) a0%:E).
Variables (u b c : R).
Local Notation cost := ((1/4)^+p*b^+2*c/2).
Hypotheses (rp : 0 < r) (ap : 0 < a) (up : 0 < u)
  (bp : 0 < b) (cp : 0 < c) (p2 : (2 <= p)%N)
  (coords : forall x, t x = (N (base x))^+2).
Variables (h : nat) (C : R) (H D : X -> R).
Local Notation disk := [set x | t x < r^+2].
Local Notation G := (fun x => phi x*((H x)^+2+(D x)^+2)).
Hypotheses (order : (m+4 <= h)%N) (c0 : 0 <= C)
  (hp : forall x, 0 <= H x) (dp : forall x, 0 <= D x).

(** Source for [aer_curvature_at_witness]: blueprint ce:weights,
    eq:ce:curvature. When the order is at least m, the extra powers
    of the witness scale allow comparison at a single point with
    the integral over the whole ball. *)
Lemma aer_curvature_at_witness (x : X) (J ell : R) :
  int J -> disk x -> 0 < ell <= 1 -> 4*(u*ell) <= r/2 ->
  H x+D x <= C*ell^+(2*h-4) ->
  (forall w, N (base x-w) <= 4*(u*ell) -> exists A : set X,
    ((c*ell^+m)%:E <= mu A)%E /\
    forall y, A y -> N (base y-w) <= u*ell /\ b*ell^+h <= z y) ->
  G x <= C^+2/cost*J.
Proof.
move=> ji tx e small bound data.
have ep := (andP e).1.
have yr : N (base x) < r.
  have hx : t x < r^+2 := tx; rewrite coords in hx.
  rewrite ltNge; apply/negP=> rev.
  by move: hx; rewrite ltNge (lerXn2r 2 (ltW rp) (inner_norm_nonnegative hB _) rev).
have low := @aer_curvature_ball R X mu mm m p a r t z base u b c rp ap up bp p2
  coords (base x) ell (ell^+h) J yr ep small (exprn_gt0 h ep) ji data.
have q0 : 0 < (1/4:R) by rewrite divr_gt0.
have pc : 0 < cost.
  have val := mulr_gt0 (mulr_gt0 (exprn_gt0 p q0) (exprn_gt0 2 bp)) cp.
  by rewrite divr_gt0.
have tp : 0 <= t x by rewrite coords sqr_ge0.
have phi0 := mulr_ge0 (ltW ap) (andP (aer_phi_bounds p r tp)).1.
have curv := (aer_curvature_power order e (hp x) (dp x) c0 bound).2.
apply: (le_trans (ler_wpM2l phi0 curv)).
have nn : 0 <= C^+2/cost by rewrite divr_ge0 ?sqr_ge0 ?ltW.
apply: (le_trans _ (ler_wpM2l nn low)).
by rewrite [in leRHS]mulrA divfK ?(gt_eqF pc) // coords le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_curvature_integral_bound]: blueprint ce:weights,
    eq:ce:curvature. Integrate the pointwise comparison on the tube.
    The second moment may vanish. *)
Theorem aer_curvature_integral_bound (J B M : R) :
  int J -> is_measure_integral mu (real_total_integrand G) B%:E ->
  (mu disk <= M%:E)%E ->
  (forall x, disk x -> G x <= C^+2/cost*J) ->
  B <= (C^+2/cost*M)*J.
Proof.
move=> ji gi mass compare.
have j0 : 0 <= J.
  apply: (aer_real_integral_nonnegative mm ji).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
  have tx : 0 <= t x by rewrite coords sqr_ge0.
  exact (mulr_ge0 (mulr_ge0 (ltW ap) (andP (aer_phi_bounds p r tx)).1) (sqr_ge0 _)).
have q0 : 0 < (1/4:R) by rewrite divr_gt0.
have pc : 0 < cost.
  have val := mulr_gt0 (mulr_gt0 (exprn_gt0 p q0) (exprn_gt0 2 bp)) cp.
  by rewrite divr_gt0.
have nn : 0 <= C^+2/cost*J := mulr_ge0 (divr_ge0 (sqr_ge0 C) (ltW pc)) j0.
have off x : ~ disk x -> G x = 0.
  move=> out; have high : r^+2 <= t x by rewrite leNgt; apply/negP.
  have pp := leq_trans (erefl true : (1 <= 2)%N) p2.
  by rewrite (aer_phi_outside pp rp high) mulr0 mul0r.
have upper : measure_almost_everywhere mu [set x | G x <= C^+2/cost*J].
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
  case: (pselect (disk x))=> tx; first exact (compare x tx).
  by change (phi x*(H x ^+2 + D x ^+2) <= C^+2/cost*J); rewrite (off x tx).
rewrite mulrAC.
case: (eqVneq (C^+2/cost*J) 0)=> [eqn|ne].
- rewrite eqn mul0r.
  have zero := real_total_integral_scale mm 0 gi.
  rewrite mul0r in zero.
  apply: (aer_real_integral_le_ae mm gi zero).
  apply: (measure_almost_everywhere_mono mm _ upper)=> x hx.
  change (G x <= 0*G x); rewrite mul0r -eqn; exact hx.
have strict : 0 < C^+2/cost*J by rewrite lt_neqAle eq_sym ne.
apply: (aer_mass_upper_level mm strict gi upper _ mass)=> x gx.
by apply: contrapT=> out; rewrite (off x out) ltxx in gx.
Qed.

End CurvatureCharge.
