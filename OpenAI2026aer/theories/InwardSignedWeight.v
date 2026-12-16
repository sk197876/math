(** OpenAI (2026), Lemma 8.1. The signed test in physical and unit coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  MetricClosedBalls EuclideanClosedBallCompact RealMetricBackground CompactSupportFunctionUP.
From OpenAI2026aer Require Import BaseDilation DilationBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSignedWeight.
Variable R : realType.


Section Metric.
Variable X : metricType R.

(** Source for [aer_inward_signed_weight]: blueprint eq:sx:signed:weight.
    Write the Lipschitz bound without dividing by the radius. *)
Record aer_inward_signed_weight (z : X) (l : R) (w : X -> R) : Prop := {
  (** Source for [aer_inward_signed_range]: blueprint eq:sx:signed:weight. *)
  aer_inward_signed_range : forall x, 0 <= w x <= 1;
  (** Source for [aer_inward_signed_lipschitz]: blueprint eq:sx:signed:weight. *)
  aer_inward_signed_lipschitz : forall x y, `|w x-w y|* l <= mdist x y;
  (** Source for [aer_inward_signed_zero]: blueprint eq:sx:signed:weight. *)
  aer_inward_signed_zero : forall x, l <= mdist z x -> w x = 0
}.

(** Source for [aer_inward_lipschitz_continuous]: blueprint eq:sx:signed:weight.
    Use the real line with the absolute value distance. *)
Lemma aer_inward_lipschitz_continuous (w : X -> R) (l C : R) :
  0 < l -> 0 < C -> (forall x y, `|w x-w y|* l <= C*mdist x y) ->
  continuous (fun x => (w x : real_line_metric R)).
Proof.
move=> lp cp diff x U near.
have [r rp low] := (metricType_numDomainType.nbhs_mdistP (w x : real_line_metric R) _).1 near.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
exists (r* l/C); first exact (divr_gt0 (mulr_gt0 rp lp) cp).
move=> y close; apply: (low (w y)).
change (is_true (`|w x-w y| < r)).
rewrite -(ltr_pM2r lp).
apply: (le_lt_trans (diff x y)).
have near0 : mdist x y < r* l/C := close.
rewrite ltr_pdivlMr // in near0.
by rewrite mulrC.
Qed.

(** Source for [aer_inward_signed_bound]: blueprint eq:sx:signed:weight.
    Recover the usual Lipschitz constant in physical units. *)
Lemma aer_inward_signed_bound (z : X) (l : R) (w : X -> R) :
  0 < l -> aer_inward_signed_weight z l w ->
  forall x y, `|w x-w y| <= (1/l)*mdist x y.
Proof.
move=> lp weight x y.
by rewrite div1r mulrC ler_pdivlMr //; exact (aer_inward_signed_lipschitz weight x y).
Qed.
End Metric.

Variable m : nat.
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation weight := (@aer_inward_signed_weight X).
Variables (z : X) (l : R).
Hypothesis lp : 0 < l.
Local Notation F := (aer_base_dilation z l).
Local Notation G := (aer_base_inverse z l).

(** Source for [aer_inward_signed_compact]: blueprint eq:sx:signed:weight.
    The support may meet the sphere. The test itself is zero there. *)
Theorem aer_inward_signed_compact (w : X -> R) :
  weight z l w -> K w /\ real_function_support w `<=` metric_closed_ball z l.
Proof.
move=> input.
have sub : real_function_support w `<=` metric_closed_ball z l.
  apply: (@real_function_support_in_closed_set R X w _ (@metric_closed_ball_closed R X z l)).
  move=> x out; apply: (aer_inward_signed_zero input).
  by rewrite leNgt; apply/negP=> lt; apply: out; exact: ltW.
split=> //; split.
- apply: (@aer_inward_lipschitz_continuous X w l 1 lp ltr01)=> x y.
  by rewrite mul1r; exact (aer_inward_signed_lipschitz input x y).
exact (subclosed_compact (@real_function_support_closed R X w)
  (@euclidean_closed_metric_ball_compact R m z l) sub).
Qed.

(** Source for [aer_inward_scaled_distance]: blueprint st:scaling.
    Translate after scaling by the working radius. *)
Lemma aer_inward_scaled_distance (x y : X) :
  @mdist R X (F x) (F y) = l*mdist x y.
Proof.
rewrite !inner_metric_distanceE /F /aer_base_dilation.
by rewrite opprD addrA (addrAC (l *: x) z) addrK
  -scalerBr inner_normZ (gtr0_norm lp).
Qed.

(** Source for [aer_inward_signed_dilation]: blueprint sx:new-comments
    and eq:in:bulksigned. The sign, size, support and Lipschitz
    requirements are equivalent in the two systems of coordinates. *)
Theorem aer_inward_signed_dilation (w : X -> R) :
  weight z l w <-> weight 0 1 (fun x => w (F x)).
Proof.
have radial x : @mdist R X z (F x) = @mdist R X 0 x * l.
  by rewrite (aer_dilation_distance z lp) (metric_sym (0:X)) inner_metric_distanceE subr0 mulrC.
split=> input; constructor.
- by move=> x; exact (aer_inward_signed_range input (F x)).
- move=> x y; rewrite mulr1 -(ler_pM2r lp).
  by rewrite [mdist x y* l]mulrC -aer_inward_scaled_distance; exact (aer_inward_signed_lipschitz input _ _).
- move=> x far; apply: (aer_inward_signed_zero input).
  by rewrite radial; exact (ler_peMl (ltW lp) far).
- move=> x; rewrite -(aer_base_inverseK z lp x).
  exact (aer_inward_signed_range input _).
- move=> x y.
  have le := aer_inward_signed_lipschitz input (G x) (G y).
  rewrite !aer_base_inverseK // mulr1 in le.
  apply: (le_trans (ler_wpM2r (ltW lp) le)).
  by rewrite mulrC -aer_inward_scaled_distance !aer_base_inverseK.
move=> x far; rewrite -(aer_base_inverseK z lp x).
apply: (aer_inward_signed_zero input).
by rewrite -(ler_pM2r lp) mul1r -radial (aer_base_inverseK z lp x).
Qed.

(** Source for [aer_inward_signed_inverse]: blueprint sx:new-comments.
    A test given on the unit ball has the required support and
    Lipschitz constant after the inverse coordinate change. *)
Theorem aer_inward_signed_inverse (v : X -> R) :
  weight 0 1 v -> weight z l (fun x => v (G x)).
Proof.
move=> unit; apply: (aer_inward_signed_dilation _).2.
have same : (fun x : X => v (G (F x))) = v.
  by apply: funext=> x; rewrite (aer_base_dilationK z lp).
by rewrite same.
Qed.
End InwardSignedWeight.
