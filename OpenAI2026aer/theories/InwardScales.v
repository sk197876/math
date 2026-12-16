(** OpenAI (2026), Lemma 8.1. The collar widths and the two normalised tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness MeasureSubsetIntegral.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import MassExcess MassLinear RadialKernel RadialWeights
  InwardCollarDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardScales.
Variable R : realType.
Local Notation pow := (@real_power R).


(** Source for [aer_inward_sigma]: blueprint in:collar.
    Take beta equal to one eighth. This yields the quarter
    power in the total error and in the cell radius. *)
Definition aer_inward_sigma (d : R) := pow d (1/8).

Local Notation sigma := aer_inward_sigma.

(** Source for [aer_inward_sigma_square]: blueprint eq:in:thinmass. *)
Lemma aer_inward_sigma_square (d : R) :
  0 < d -> sigma d^+2 = pow d (1/4).
Proof.
move=> dp.
have eqn : (1/8+1/8 : R) = 1/4 by lra.
by rewrite /aer_inward_sigma expr2 -real_power_add_exponents_positive // eqn.
Qed.

(** Source for [aer_inward_scales]: blueprint in:collar.
    One choice of the height threshold ensures both the size
    of the wider collar and the bound on physical height
    needed by the first variation estimate. *)
Theorem aer_inward_scales :
  exists delta : R, 0 < delta /\ forall d r,
    0 < d <= delta -> d <= 1 -> r <= 1 ->
    [ /\ 0 < sigma d, 8*sigma d <= 1 & d*r <= sigma d^+2 ].
Proof.
have eight : 0 < (8:R) by lra.
have ep : 0 < (1/8:R) by lra.
have quarter : 0 < (1/4:R) by lra.
exists (pow (1/8) 8); split; first exact (real_power_strictly_positive 8 ep).
move=> d r /andP[dp small] d1 r1; split.
- exact (real_power_strictly_positive _ dp).
- have le := real_power_monotone (ltW dp) small ep.
  have eqn : (1/8:R) = 8^-1 by rewrite div1r.
  have exact0 := real_power_root_cancel (ltW ep) eight.
  rewrite -eqn mul1r in exact0.
  rewrite exact0 in le.
  move: le; by rewrite ler_pdivlMr // mulrC.
rewrite (aer_inward_sigma_square dp).
have lo : (1/4:R) <= 1 by lra.
have hi := real_power_exponent_order_below_one (ltW dp) d1 quarter lo.
rewrite (real_power_one_exponent (ltW dp)) in hi.
exact (le_trans (ler_piMr (ltW dp) r1) hi).
Qed.

(** Source for [aer_inward_height_ratio]: blueprint eq:in:localscalar.
    The squared ratio between the relative height and the
    relative radius of a cell supplies the power three halves. *)
Lemma aer_inward_height_ratio (d : R) :
  0 < d -> (d / sigma d^+2)^+2 = pow d (3/2).
Proof.
move=> dp.
have up : 0 < sigma d^+2 by rewrite aer_inward_sigma_square //; exact: real_power_strictly_positive.
have eq0 : (3/4+1/4:R) = 1 by lra.
have eq1 : (3/4+3/4:R) = 3/2 by lra.
have eqn : d/sigma d^+2 = pow d (3/4).
  apply: (mulIf (lt0r_neq0 up)).
  by rewrite divfK ?gt_eqF // aer_inward_sigma_square // -real_power_add_exponents_positive //
    eq0 real_power_one_exponent ?ltW.
by rewrite eqn expr2 -real_power_add_exponents_positive // eq1.
Qed.

Variables (X : choiceType) (S : set X) (nu H : set X -> \bar R) (q : R).
Local Notation mass := (aer_mass_excess S nu H q).
Hypotheses (mn : is_measure nu) (mh : is_measure H).

(** Source for [aer_inward_mass_pair]: blueprint eq:in:collarestimates.
    Recover the two multipliers used in the frequency inequalities
    from their unit bounds. The second multiplier is divided by
    the positive number D before applying the estimate. *)
Lemma aer_inward_mass_pair (w g : X -> R) (D B : R) :
  0 < D ->
  (exists a, mass (fun y => w y*1) a /\ `|a| <= B) ->
  (exists a, mass (fun y => w y*(g y/D)) a /\ `|a| <= B) ->
  exists a b, [ /\ mass w a, `|a| <= B, mass (fun y => w y*g y) b & `|b| <= D*B ].
Proof.
move=> dp [a [ai al]] [u [ui ul]].
have eqn : (fun y => w y*1) = w by apply: funext=> y; rewrite mulr1.
rewrite eqn in ai.
exists a,(D*u); split=> //.
- have lin := aer_mass_linear mn mh D 0 ui ui.
  rewrite mul0r addr0 in lin.
  move: lin; congr (mass _ _).
  apply: funext=> y.
  by rewrite mul0r addr0 mulrCA [D*_]mulrC divfK ?gt_eqF.
rewrite normrM (gtr0_norm dp).
exact (ler_wpM2l (ltW dp) ul).
Qed.

(** Source for [aer_inward_mass_partition]: blueprint eq:in:collarestimates.
    Keep the signed bulk weight unchanged when subtracting it
    from the full test. *)
Lemma aer_inward_mass_partition (p : nat) (r h a : R)
    (f : R -> R) (g s : X -> R) :
  (fun y => (r^+2*(a*aer_phi p r (s y)) - a*r^+2*aer_inward_bulk p r h f (s y))*g y) =
  (fun y => a*r^+2*(g y*aer_inward_thin p r h f (s y))).
Proof.
by apply: funext=> y; rewrite /aer_inward_bulk; ring.
Qed.
End InwardScales.
