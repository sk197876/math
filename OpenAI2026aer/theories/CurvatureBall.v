(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Height on the inward ball controls the radial weight at the
    original point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP.
From OpenAI2026aer Require Import RadialWeights MassLevels.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import RadialKernel PayingWeights InwardBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurvatureBall.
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

(** Source for [aer_curvature_ball]: blueprint ce:weights,
    proof of eq:ce:curvature. Use the weight comparison at the
    original point of the cell and the height on the inward ball. *)
Lemma aer_curvature_ball (y : E) (ell g J : R) :
  N y < r -> 0 < ell -> 4*(u*ell) <= r/2 -> 0 < g -> int J ->
  (forall w, N (y-w) <= 4*(u*ell) -> exists A : set X,
    ((c*ell^+m)%:E <= mu A)%E /\
    forall x, A x -> N (base x-w) <= u*ell /\ b*g <= z x) ->
  cost*((a*aer_phi p r ((N y)^+2))*g^+2*ell^+m) <= J.
Proof.
move=> yr ep small gp ji balls.
have [w [near pay]] := aer_paying_ball rp up ep small (ltW yr) p2.
have [A [mass good]] := balls w near.
have yy : 0 <= N y <= r by rewrite inner_norm_nonnegative ltW.
have rad : 0 < aer_phi p r ((N y)^+2).
  have dp : 0 < (r-N y)/r by rewrite divr_gt0 ?subr_gt0.
  exact (exprn_gt0 p (lt_le_trans dp (andP (aer_boundary_weight rp yy)).1)).
pose s := a*((1/4)^+p*aer_phi p r ((N y)^+2)).
have qp : 0 < (1/4:R) by rewrite divr_gt0.
have sp := mulr_gt0 ap (mulr_gt0 (exprn_gt0 p qp) rad).
have bg := mulr_gt0 bp gp.
have pos : 0 < s*(b*g)^+2 := mulr_gt0 sp (exprn_gt0 2 bg).
have half : 0 < s*(b*g)^+2/2 by rewrite divr_gt0.
have nn x : 0 <= f x.
  have tx : 0 <= t x by rewrite coords sqr_ge0.
  exact (mulr_ge0 (mulr_ge0 (ltW ap) (andP (aer_phi_bounds p r tx)).1) (sqr_ge0 _)).
have high x : A x -> s*(b*g)^+2/2 < f x.
  move=> ax; have [xw bound] := good x ax.
  have [_ _ compare] := pay _ xw.
  have same : N (y-y) <= u*ell by rewrite subrr inner_norm0 mulr_ge0 ?ltW.
  have lower := (compare y same (ltW yr)).1.
  have h2 : s*(b*g)^+2/2 < s*(b*g)^+2 by lra.
  apply: (lt_le_trans h2); rewrite coords.
  exact (ler_pM (ltW sp) (sqr_ge0 _) (ler_wpM2l (ltW ap) lower)
    (lerXn2r 2 (ltW bg) (le_trans (ltW bg) bound) bound)).
apply: (le_trans _ (aer_mass_lower_level mm half ji nn high mass)).
by rewrite /s le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

End CurvatureBall.
