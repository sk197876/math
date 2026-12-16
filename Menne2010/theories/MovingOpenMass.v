(** Menne (2010), proof of 3.2, p. 380.
    Pass the mass bound to the limiting open cone
    by testing with compactly supported continuous
    functions whose supports eventually lie in the
    moving open sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology sequences lra.
From Federer Require Import CompactSupportFunctionUP CompactOpenContentUP
  RadonPositiveCompactOpenContent MeasureUP RadonMeasureUP RadonBorelRegularity
  LocalizedCompactCutoffUP LocalizedCompactCutoff CompactCutoffUP
  RealTotalCharacteristicBounds ExtendedRealBoundsUP.
From Allard Require Import AllardWeakTopology AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne_moving_open_mass_bound (R : realType) (X : topologicalType)
    (mu_j : nat -> set X -> \bar R) (mu : set X -> \bar R)
    (U_j : nat -> set X) (U : set X) (b_j : nat -> R) (b : R) :
  locally_compact [set: X] ->
  (forall j, is_measure (mu_j j) /\ is_radon_measure (mu_j j)) ->
  is_measure mu -> is_radon_measure mu ->
  (forall f : X -> R, compactly_supported_continuous_functions f ->
    (fun j => radon_value (mu_j j) f) @ \oo --> radon_value mu f) ->
  (fun j => (b_j j : R^o)) @ \oo --> b ->
  open U -> (forall j, open (U_j j)) ->
  (forall K : set X, compact K -> K `<=` U ->
    \forall j \near \oo, K `<=` U_j j) ->
  (\forall j \near \oo, (mu_j j (U_j j) <= (b_j j)%:E)%E) ->
  (mu U <= b%:E)%E.
Proof.
move=> local_compact measure_radon_j measure_mu radon_mu converges converges_b
  open_U open_Uj containment bound_j.
have content rho : is_measure rho -> is_radon_measure rho ->
    is_compact_open_content (@radon_value R X rho) rho.
  move=> measure_rho radon_rho.
  apply: (@radon_positive_compact_open_content R X rho measure_rho radon_rho _ local_compact).
  by move=> f hf; exact: (@radon_value_integral R X rho measure_rho radon_rho f hf.1).
apply: (extended_real_supremum_least (content mu measure_mu radon_mu U open_U)).
move=> z [f [test_f ->]]; rewrite lee_fin.
have [compact_f [range_f support_f]] := test_f.
have compact_support := compact_f.2.
have eventually_test := containment _ compact_support support_f.
have eventually_bound : \forall j \near \oo, radon_value (mu_j j) f <= b_j j.
  near=> j.
  have support_j : real_function_support f `<=` U_j j by near: j.
  have test_j : is_compact_open_test_function (U_j j) f.
    by split; [exact: compact_f | split].
  have [measure_j radon_j] := measure_radon_j j.
  have content_j := content (mu_j j) measure_j radon_j (U_j j) (open_Uj j).
  have integral_le : ((radon_value (mu_j j) f)%:E <= mu_j j (U_j j))%E.
    apply: (extended_real_supremum_upper content_j); by exists f.
  have mass_le : (mu_j j (U_j j) <= (b_j j)%:E)%E by near: j.
  by have h := le_trans integral_le mass_le; rewrite lee_fin in h.
case: (lerP (radon_value mu f) b)=> // too_large.
pose c := (radon_value mu f + b)/2.
have lower_c : b < c by rewrite /c; lra.
have upper_c : c < radon_value mu f by rewrite /c; lra.
have eventual_lt := real_cvg_eventually_lt converges_b lower_c.
have eventual_gt := real_cvg_eventually_gt (converges f compact_f) upper_c.
have impossible : \forall j \near \oo, False.
  near=> j.
  have h1 : b_j j < c by near: j.
  have h2 : c < radon_value (mu_j j) f by near: j.
  have h3 : radon_value (mu_j j) f <= b_j j by near: j.
  by move: (lt_le_trans (lt_trans h1 h2) h3); rewrite ltxx.
by have [j bad] := @filter_ex _ _ _ _ impossible.
Unshelve. all: end_near.
Qed.

(** The weak limit keeps the uniform lower bound on
    each of the fixed compact balls used in 3.2. *)
Theorem menne_compact_mass_lower_limit (R : realType) (X : topologicalType)
    (mu_j : nat -> set X -> \bar R) (mu : set X -> \bar R)
    (K : set X) (b : R) :
  locally_compact [set: X] ->
  (forall j, is_measure (mu_j j) /\ is_radon_measure (mu_j j)) ->
  is_measure mu -> is_radon_measure mu ->
  (forall f : X -> R, compactly_supported_continuous_functions f ->
    (fun j => radon_value (mu_j j) f) @ \oo --> radon_value mu f) ->
  compact K -> (\forall j \near \oo, (b%:E <= mu_j j K)%E) ->
  (b%:E <= mu K)%E.
Proof.
move=> local_compact measure_radon_j measure_mu radon_mu converges compact_K bound_j.
apply: (radon_outer_greatest radon_mu)=> U open_U KU.
pose f := @localized_compact_cutoff R X K U (radon_hausdorff radon_mu)
  local_compact compact_K open_U KU.
have hf := @localized_compact_cutoff_specification R X K U (radon_hausdorff radon_mu)
  local_compact compact_K open_U KU.
have laws := localized_compact_cutoff_laws hf.
have compact_f := compact_cutoff_function laws.
have test_f : is_compact_open_test_function U f.
  by split; first exact: compact_f; split; [exact: compact_cutoff_range laws |
    exact: localized_compact_cutoff_support hf].
have mass_lower_j j : (mu_j j K <= (radon_value (mu_j j) f)%:E)%E.
  have [measure_j radon_j] := measure_radon_j j.
  have measurable_K := radon_compact_measurable measure_j radon_j compact_K.
  have positive_f x : 0 <= f x := (andP (compact_cutoff_range laws x)).1.
  have equal_K x : K x -> 1 <= f x.
    move=> hx.
    have one : f x = 1 := compact_cutoff_on_set laws hx.
    by rewrite one.
  have h := @real_total_integral_level_lower_bound R X (mu_j j) measure_j
    K f (radon_value (mu_j j) f)%:E 1 measurable_K ltr01
    (@radon_value_integral R X (mu_j j) measure_j radon_j f compact_f) positive_f equal_K.
  by rewrite mul1e in h.
have b_le : b <= radon_value mu f.
  case: (lerP b (radon_value mu f))=> // reverse.
  have ev := real_cvg_eventually_lt (converges f compact_f) reverse.
  have contradiction : \forall j \near \oo, False.
    near=> j.
    have lower : (b%:E <= mu_j j K)%E by near: j.
    have higher : b <= radon_value (mu_j j) f.
      by have h := le_trans lower (mass_lower_j j); rewrite lee_fin in h.
    have below : radon_value (mu_j j) f < b by near: j.
    by move: (lt_le_trans below higher); rewrite ltxx.
  by have [j bad] := @filter_ex _ _ _ _ contradiction.
apply: le_trans _ (_ : ((radon_value mu f)%:E <= mu U)%E); first by rewrite lee_fin.
have content : is_compact_open_content (@radon_value R X mu) mu.
  apply: (@radon_positive_compact_open_content R X mu measure_mu radon_mu _ local_compact).
  by move=> g hg; exact: (@radon_value_integral R X mu measure_mu radon_mu g hg.1).
apply: (extended_real_supremum_upper (content U open_U)); by exists f.
Unshelve. all: end_near.
Qed.
