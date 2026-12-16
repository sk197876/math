(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    The lower bound for the relative height at a witnessing failure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP.
From OpenAI2026aer Require Import RadialWeights MassLevels.
From Federer Require Import RealPower RealPowerNaturalHausdorff.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities.
From OpenAI2026aer Require Import InwardBall SeparatedHeight HeightUpper.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightWitness.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (m p : nat) (a r : R) (t z h : X -> R).
Local Notation f := (fun x => a*aer_psi p r (t x)*(z x)^+2*h x).
Local Notation disk := [set x | t x < r^+2].
Local Notation ae := (measure_almost_everywhere mu).
Local Notation int a0 := (is_measure_integral mu (real_total_integrand f) a0%:E).
Hypotheses (rp : 0 < r) (ap : 0 < a) (normal : a*r^+m = 1)
  (t0 : forall x, 0 <= t x) (hb : forall x, 0 <= h x <= 1).
Local Notation E := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Variables (u b c B : R).
Local Notation q := (m+p.-1)%N.
Local Notation J := ((2+q)%N%:R:R).
Local Notation coef := (B^+q/(c*u^+p.-1*(b/B)^+2/4)).
Hypotheses (up : 0 < u) (bp : 0 < b) (cp : 0 < c) (Bp : 0 < B).
Variable base : X -> E.

(** Source for [aer_separated_balls]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. The map base gives
    normal coordinates on the centre and g is the height scale of the
    failed fit. The lower mass bound is required on each permitted
    subball. *)
Definition aer_separated_balls (y : E) (ell g : R) :=
  forall w, N (y-w) <= 4*(u*ell) -> exists Y : set X,
    ((c*ell^+m)%:E <= mu Y)%E /\
    forall x, Y x -> [ /\ N (base x-w) <= u*ell, t x = (N (base x))^+2,
      b*g <= z x & 1/2 <= h x ].

(** Source for [aer_height_witness]: blueprint ce:weights,
    eq:ce:payingheight to eq:ce:height. The comparison with the
    supremum gives d times r at most B times g. The bound g at most
    ell suffices for the stated exponent. *)
Theorem aer_height_witness (y : E) (d H ell g : R) :
  (2 <= p)%N -> 0 < d -> int H -> 0 < ell -> 4*(u*ell) <= r/2 ->
  N y <= r -> d*r <= B*g -> g <= ell -> aer_separated_balls y ell g ->
  0 < H /\ real_power d J <= coef*(H/r^+2).
Proof.
move=> p2 dp hi ep small inside high ge balls.
have [w [near pay]] := aer_paying_ball rp up ep small inside p2.
have [Y [mass good]] := balls w near.
have bu := divr_gt0 bp Bp.
have kp := exprn_gt0 p.-1 up.
have low : c*u^+p.-1*(b/B)^+2/4*d^+2*(ell/r)^+q <= H/r^+2.
  apply: (@aer_separated_height R X mu mm m p a r t z h rp ap normal t0 hb
    d ell (b/B) c (u^+p.-1) Y H dp ep bu kp hi mass).
  move=> x yx; have [xw eqn bz hh] := good x yx.
  have [_ weight _] := pay _ xw.
  split=> //; last by rewrite eqn.
  apply: (le_trans _ bz).
  rewrite -mulrA; apply: (le_trans (ler_wpM2l (ltW bu) high)).
  by rewrite mulrA divfK ?(gt_eqF Bp).
have linear : d <= B*(ell/r).
  by rewrite mulrA ler_pdivlMr //; exact (le_trans high (ler_wpM2l (ltW Bp) ge)).
split; last exact (@aer_separated_power R m p r d ell (b/B) c (u^+p.-1) B H
  dp ep bu cp kp Bp linear low).
have pos : 0 < c*u^+p.-1*(b/B)^+2/4*d^+2*(ell/r)^+q.
  have head : 0 < c*u^+p.-1*(b/B)^+2/4.
    exact (divr_gt0 (mulr_gt0 (mulr_gt0 cp kp) (exprn_gt0 2 bu)) (ltr0n R 4)).
  exact (mulr_gt0 (mulr_gt0 head (exprn_gt0 2 dp)) (exprn_gt0 q (divr_gt0 ep rp))).
by move: (lt_le_trans pos low); rewrite ltr_pdivlMr ?exprn_gt0 // mul0r.
Qed.

End HeightWitness.
