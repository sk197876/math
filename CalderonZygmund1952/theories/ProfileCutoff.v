(** OpenAI Lemma 2.4. A smooth scalar cutoff for the
    regularisation of the Newtonian field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormRegularity.
From Federer Require Import NormHigherCurveDerivativeUP
  ContinuousMultilinearSealed ScalarSmoothSequenceUP ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ProfileCutoff.
Variable R : realType.
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation g := (@ScalarUnitCutoff.value R).
Local Notation laws := (@ScalarUnitCutoff.laws R).
Local Notation cls := (norm_class_all_orders hR hR (fun _ => True)).
Local Notation lin := (@scalar_coefficient_linear_map R R^o).
Local Notation dif := (@has_norm_differential R R^o R^o abs abs (fun _ => True)).

(** Source for [cz_cutoff_sign]: Federer 3.1.11, p. 223.
    Take positive increments in the differential inequality
    for the nonincreasing cutoff. *)
Lemma cz_cutoff_sign (x b : R) :
  dif g x (lin b) -> b <= 0 /\ (1 <= x -> b = 0).
Proof.
move=> df.
have slope (e : R) : 0 < e -> exists t : R, 0 < t /\
    `|g (x+t)-g x-t*b| <= e*t.
  move=> ep; have [d [dp rem]] := norm_differential_remainder df ep.
  have tp : 0 < d/2 by rewrite divr_gt0 // ltr0n.
  have small : `|d/2| < d by rewrite (ger0_norm (ltW tp)); lra.
  exists (d/2); split=> //.
  by move: (rem _ I small); rewrite (ger0_norm (ltW tp)).
have bn : b <= 0.
  rewrite leNgt; apply/negP=> bp.
  have ep : 0 < b/2 by lra.
  have [t [tp le]] := slope (b/2) ep.
  have show_le : x <= x+t by lra.
  have mono := scalar_unit_cutoff_nonincreasing laws (show_le).
  have cmp' := ler_norm (- (g (x+t)-g x-t*b)).
  rewrite normrN in cmp'.
  have lt : b/2*t < t*b by rewrite mulrC ltr_pM2l //; lra.
  by lra.
split=> // far.
apply/eqP; rewrite eq_le bn /= leNgt; apply/negP=> neg.
have ep : 0 < -b/2 by lra.
have [t [tp le]] := slope (-b/2) ep.
have ft : 1 <= x+t by lra.
rewrite (scalar_unit_cutoff_upper laws ft) (scalar_unit_cutoff_upper laws far)
  subrr sub0r normrN normrM (ger0_norm (ltW tp)) (ler0_norm (ltW neg)) in le.
have lt : -b/2*t < t*(-b) by rewrite mulrC ltr_pM2l //; lra.
by move: lt; rewrite ltNge le.
Qed.

(** Source for [cz_cutoff_derivative]: Federer 3.1.11, p. 223.
    Choose the first derivative from the smooth sequence of
    the cutoff. The shifted sequence gives its smoothness. *)
Lemma cz_cutoff_derivative :
  exists d : R -> R, [ /\ cls g, cls d, forall x, dif g x (lin (d x)),
    forall x, d x <= 0 & forall x, 1 <= x -> d x = 0 ].
Proof.
have [F [eq df]] := @ScalarUnitCutoff.smooth_derivatives R.
have dg x : dif g x (lin (F 1%N x)).
  by have h := df 0%N x; rewrite (funext eq) in h.
have sm (f : R -> R) (u : nat -> R -> R) :
    is_scalar_smooth_derivative_sequence f u -> cls f.
  exact (@scalar_smooth_sequence_class_infinity R
    (fun j => @ContinuousMultilinear.space R j R^o R^o abs abs hR hR)
    (fun j => @ContinuousMultilinear.evaluation R j R^o R^o abs abs hR hR)
    (fun j => @ContinuousMultilinear.norm R j R^o R^o abs abs hR hR)
    (fun j => @ContinuousMultilinear.laws R j R^o R^o abs abs hR hR) f u).
exists (F 1%N); split=> //.
- exact (sm g F (conj eq df)).
- by apply: (sm _ (fun k => F k.+1)); split=> // k; exact (df k.+1).
- by move=> x; exact (cz_cutoff_sign (dg x)).1.
by move=> x; exact (cz_cutoff_sign (dg x)).2.
Qed.
End ProfileCutoff.
