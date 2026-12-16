(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The second moment has a lower bound at the selected radii. The
    higher moment then gives a positive lower bound for the normalised
    mass of the set on which the height is nonzero. We use Young's
    inequality in the proof of Federer (1969), 2.4.14, p. 88. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  YoungPowerInequality ConjugateExponents MeasureUP MeasureBasic
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  RealTotalCharacteristicBounds CardinalProductCounterexample.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Concentration.
Variable R : realType.
Local Notation pow := (@real_power R).
Local Notation dual := (@finite_conjugate_exponent R).

(** Source for [aer_young_height_bound]: blueprint in:finish,
    eq:in:highermoment. Apply Young's inequality to the square of
    the normalised height and a positive constant. *)
Lemma aer_young_height_bound (p H y z : R) :
  2 < p -> 0 < H -> 0 < y -> 0 <= z ->
  (y / H) * z^+2 - (pow H (p/2))^-1 * pow z p <= pow y (dual (p/2)).
Proof.
move=> p2 H0 y0 z0.
pose a := p/2.
have a1 : 1 < a by rewrite /a ltr_pdivlMr // mul1r.
have a0 := lt_trans ltr01 a1.
have b1 := finite_conjugate_exponent_strict a1.
have b0 := lt_trans ltr01 b1.
have bq := finite_conjugate_exponent_reciprocals a1.
have z2 : 0 <= z^+2 by rewrite sqr_ge0.
have x0 : 0 <= z^+2 / H := divr_ge0 z2 (ltW H0).
have young := young_power_inequality a0 b0 bq x0 (ltW y0).
have bound t w : 1 < t -> t^-1 * pow w t <= pow w t.
  move=> t1; apply: ler_piMl; first exact: real_power_nonnegative.
  by rewrite invf_le1 ?ltW //; exact: lt_trans ltr01 t1.
have estimate := le_trans young (lerD (bound a _ a1) (bound _ _ b1)).
have power : pow (z^+2) a = pow z p.
  rewrite -(@real_power_natural_exponent R z 2 z0) real_power_positive_iterate //.
  by rewrite /a mulrC divfK // pnatr_eq0.
rewrite real_power_division // power in estimate.
apply: (le_trans _ (lexx (pow y (dual a)))).
rewrite lerBlDr addrC.
have product : y/H*z^+2 = z^+2/H*y by ring.
by rewrite product [X in _ <= X + _]mulrC.
Qed.

Variable X : choiceType.
Local Notation integral mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_height_mass_lower_bound]: blueprint in:finish,
    eq:in:heightlower and eq:in:highermoment. Here v is the m-th power
    of the selected radius. The right hand side uses the outer measure
    of any set containing the points of nonzero height. *)
Theorem aer_height_mass_lower_bound (mu : set X -> \bar R) (z : X -> R)
    (I : set X) (p H v c C A B : R) :
  is_measure mu -> (forall x, 0 <= z x) -> (forall x, ~ I x -> z x = 0) ->
  2 < p -> 0 < H -> 0 < v -> 0 < c -> 0 < C ->
  integral mu (fun x => z x ^+ 2) A ->
  integral mu (fun x => pow (z x) p) B ->
  c * H * v <= A -> B <= C * pow H (p/2) * v ->
  ((C * v)%:E <= (pow (2*C/c) (dual (p/2)))%:E * mu I)%E.
Proof.
move=> is_mu positive off p2 H0 v0 c0 C0 square higher lower upper.
pose y := 2*C/c.
pose L := pow y (dual (p/2)).
pose h := pow H (p/2).
pose S := [set x | 0 < z x ^+2].
have y0 : 0 < y by rewrite /y divr_gt0 // mulr_gt0.
have L0 : 0 < L := real_power_strictly_positive _ y0.
have h0 : 0 < h := real_power_strictly_positive _ H0.
have measurable : measure_measurable mu S.
  exact: (@real_total_positive_level_measurable R X mu is_mu _ 0 square.1).
have sub : S `<=` I.
  move=> x sx; apply: contrapT=> outside.
  by move: sx; rewrite /S /mkset (off x outside) expr0n ltxx.
have first := @real_total_integral_scale R X mu is_mu _ _ (y/H) square.
have second := @real_total_integral_scale R X mu is_mu _ _ h^-1 higher.
have diff := @real_total_integral_subtract R X mu is_mu _ _ _ _ first second.
have bounded : (((y/H)*A - h^-1*B)%:E <= L%:E * mu S)%E.
  apply: (@real_total_integral_supported_upper_bound R X mu is_mu S _ _ L
    measurable L0 diff).
  - move=> x _; exact: (aer_young_height_bound p2 H0 y0 (positive x)).
  move=> x outside.
  have x0 : z x = 0.
    case: (eqVneq (z x) 0)=> // nonzero.
    exfalso; apply: outside; by rewrite /S /mkset exprn_gt0 // lt_neqAle eq_sym nonzero positive.
  have p0 : 0 < p by lra.
  by rewrite x0 expr0n real_power_zero_base ?gt_eqF // !mulr0 subrr.
have A_bound : 2*C*v <= y/H*A.
  have coefficient : 0 <= y/H by rewrite divr_ge0 ?ltW.
  apply: le_trans _ (ler_wpM2l coefficient lower).
  have equal : y/H*(c*H*v) = 2*C*v by rewrite /y; field; rewrite (gt_eqF H0) (gt_eqF c0).
  by rewrite equal.
have B_bound : h^-1*B <= C*v.
  rewrite mulrC ler_pdivrMr //.
  by rewrite [C*v*h]mulrAC.
have small : C*v <= y/H*A - h^-1*B by lra.
have small_E : ((C*v)%:E <= (y/H*A - h^-1*B)%:E)%E by rewrite lee_fin.
apply: le_trans (le_trans small_E bounded) _.
apply: lee_wpmul2l; first by rewrite lee_fin ltW.
exact: (@measure_mono R X mu is_mu S I sub).
Qed.
(** Source for [aer_minimum_influence]: blueprint in:finish,
    eq:in:influencemass. The constants c and C are independent of
    the selected radius. The two errors on the right are the base
    volume and the total variation of the signed mass defect. *)
Theorem aer_minimum_influence (p c C : R) (Q : nat) :
  2 < p -> 0 < c -> 0 < C ->
  exists e : R, 0 < e /\
    forall (mu : set X -> \bar R) (z : X -> R) (I : set X) (H v A B : R)
      (base error : \bar R),
      is_measure mu -> (forall x, 0 <= z x) -> (forall x, ~ I x -> z x = 0) ->
      0 < H -> 0 < v ->
      integral mu (fun x => z x ^+ 2) A ->
      integral mu (fun x => pow (z x) p) B ->
      c * H * v <= A -> B <= C * pow H (p/2) * v ->
      (mu I <= (Q%:R : R)%:E * base + error)%E ->
      ((e*v)%:E < base \/ (e*v)%:E < error)%E.
Proof.
move=> p2 c0 C0.
pose L := pow (2*C/c) (dual (p/2)).
have L0 : 0 < L by rewrite /L real_power_strictly_positive // divr_gt0 // mulr_gt0.
have Q0 : 0 < (Q%:R : R) + 1 by have := ler0n R Q; lra.
pose e := C/(2*L*(Q%:R+1)).
exists e; split; first by rewrite /e divr_gt0 // !mulr_gt0.
move=> mu z I H v A B base error is_mu z0 off H0 v0 square higher lower upper mass.
have paid := aer_height_mass_lower_bound is_mu z0 off p2 H0 v0 c0 C0 square higher lower upper.
case: (ltP (e*v)%:E base)=> high; first by left.
case: (ltP (e*v)%:E error)=> large; first by right.
have Qge : (0 <= (Q%:R : R)%:E)%E by rewrite lee_fin ler0n.
have Lge : (0 <= L%:E)%E by rewrite lee_fin ltW.
have bound := le_trans mass (leeD (lee_wpmul2l Qge high) large).
have small := le_trans paid (lee_wpmul2l Lge bound).
rewrite -EFinM lee_fin in small.
have identity : L*(Q%:R*(e*v)+e*v) = C*v/2.
  by rewrite /e; field; rewrite ?(gt_eqF L0) ?(gt_eqF Q0) ?pnatr_eq0.
have cv := mulr_gt0 C0 v0.
change (is_true (C*v <= L*(Q%:R*(e*v)+e*v))) in small.
rewrite identity in small; exfalso; lra.
Qed.
End Concentration.
