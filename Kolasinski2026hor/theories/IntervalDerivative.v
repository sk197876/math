(** MK2, Definition 3.6. On the interior of a compact interval the
    derivative in Definition 3.4 is the ordinary two-sided derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormDifferentialScalar
  TangentConeUP TangentOpenDomain NormedCurveDerivativeUP
  NormedCurveLocalAgreement NormHigherCurveDerivativeUP PartialFunctionUP.
From MK2 Require Import DerivativeOnSubsets.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntervalDerivative.
Variables (R : realType) (Y : lmodType R) (NY : Y -> R).
Hypothesis hNY : is_real_norm NY.
Local Notation X := R^o.
Local Notation N := (fun t : X => `|t|).
Local Notation hN := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hN).

(** Source for [mk2_interval_interior_ball]: supporting the compact
    parameter interval of MK2 3.6. Its interior contains a norm ball. *)
Lemma mk2_interval_interior_ball (a b t : R) :
  a < t < b -> norm_domain_interior N `[a,b] t.
Proof.
move=> /andP [hat htb]; exists (Num.min (t-a) (b-t)); split.
  by rewrite lt_min !subr_gt0 hat htb.
move=> h; rewrite lt_min=> /andP [ha hb].
have hNeg : -h <= `|h| by have hNegNorm := ler_norm (-h); by rewrite normrN in hNegNorm.
have hLower : -h < t-a := le_lt_trans hNeg ha.
have hUpper : h < b-t := le_lt_trans (ler_norm h) hb.
rewrite /mkset in_itv /=; apply/andP; split; lra.
Qed.

(** Source for [mk2_interval_derivative]: MK2 3.4 and 3.6,
    the exact domain and value of gamma' at an interior interval point.
    Any total representative of the interval curve has the same
    ordinary derivative there. *)
Theorem mk2_interval_derivative (g : X -> Y) (a b t : R) (v : Y) :
  a < t < b ->
  partial_function_graph (@mk2_derivative_on_subset R Y NY hNY `[a,b] g) t v <->
    has_normed_curve_derivative NY g t v.
Proof.
move=> ht; have hI := mk2_interval_interior_ball ht.
rewrite mk2_derivative_on_subsetP; split.
- move=> [_ [_ [U [f [L [_ [hD [hf hValue]]]]]]]].
  have [hU hDeriv] := (@norm_differential_real_source R Y NY hNY U f t L).1 hD.
  rewrite hValue in hDeriv.
  have [r [hr hBallU]] := hU.
  have [s [hs hBallI]] := hI.
  apply: (@normed_curve_derivative_neighbourhood_agreement R Y NY f g t
    (Num.min r s) v _ _ hDeriv).
    by rewrite lt_min hr hs.
  move=> x; rewrite lt_min=> /andP [hrx hsx].
  have hx : t+(x-t)=x by rewrite addrCA subrr addr0.
  apply: hf.
    by rewrite -hx; exact: hBallI (x-t) hsx.
  by rewrite -hx; exact: hBallU (x-t) hrx.
move=> hDeriv; split.
  apply: (@subset_closure RX `[a,b]); rewrite /mkset in_itv /=.
  by move/andP: ht=> [ha hb]; rewrite (ltW ha) (ltW hb).
split.
  move=> T hT u; apply: hT.
  by rewrite (@norm_tangent_open_domain R X N hN `[a,b] t hI).
pose L := @scalar_coefficient_linear_map R Y v.
have hOne : L 1=v by change (1*:v=v); rewrite scale1r.
exists setT,g,L; split; first exact: openT.
split.
  apply/(@norm_differential_real_source R Y NY hNY setT g t L).
  split; first exact: norm_full_domain_interior.
  by rewrite hOne.
by split.
Qed.
End IntervalDerivative.
