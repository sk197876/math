(** Allard (1972), proof of 6.4, pp. 458–459.
    A common bound on the sum of the weight and total
    first variation on an open set passes to a weak
    limit. Test the two terms by independent compact
    tests and pass their sum to the limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology normedtype sequences lra.
From Federer Require Import EuclideanInnerProduct InnerMetric CompactSupportFunctionUP
  CompactOpenContentUP RadonPositiveCompactOpenContent RealIntegralFunctionalUP
  MeasureUP MeasureBasic RadonMeasureUP ExtendedRealBoundsUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariation AllardFirstVariationFunctional AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardCompactnessOpenBounds.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation KC := (@compactly_supported_continuous_functions R GB).
Variables (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R).
Hypotheses (is_V_ : forall j, is_varifold (V_ j)) (is_V : is_varifold V).
Hypothesis converges : forall f : GB -> R, KC f ->
  (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f.

Theorem allard_compactness_open_bound (G : set X) (M : R) :
  open G -> (forall j, (varifold_weight (V_ j) G + total_first_variation (V_ j) G <= M%:E)%E) ->
  (varifold_weight V G + total_first_variation V G <= M%:E)%E.
Proof.
move=> open_G bound_j.
pose A := pi @^-1` G.
have open_A : open A.
  exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) G open_G).
have content U : is_varifold U ->
    is_compact_open_content (@radon_value R GB U) U.
  move=> [measure_U radon_U].
  apply: (@radon_positive_compact_open_content R GB U measure_U radon_U _).
  - exact: grassmann_bundle_locally_compact.
  - by move=> f hf; exact: (@radon_value_integral R GB U measure_U radon_U f hf.1).
have mass_sup := content V is_V A open_A.
have test_bound (f : GB -> R) g Dg :
    is_compact_open_test_function A f -> first_variation_admissible G g Dg ->
    radon_value V f + first_variation V Dg <= M.
  move=> test_f admissible_g.
  have [test_g _ _] := admissible_g.
  have converges_f := @converges f test_f.1.
  have converges_g := converges (@first_variation_integrand_K R n k g Dg test_g).
  have cj j : radon_value (V_ j) f + first_variation (V_ j) Dg <= M.
    have a_le : ((radon_value (V_ j) f)%:E <= V_ j A)%E.
      apply: (extended_real_supremum_upper (content (V_ j) (is_V_ j) A open_A)).
      by exists f.
    have b_le : ((first_variation (V_ j) Dg)%:E <= total_first_variation (V_ j) G)%E.
      rewrite total_first_variation_open //; apply: ereal_sup_ubound.
      by exists g, Dg.
    have h := le_trans (leeD a_le b_le) (bound_j j).
    by move: h; rewrite -EFinD lee_fin.
  case: (lerP (radon_value V f + first_variation V Dg) M)=> // too_large.
  have cvg : (fun j => (radon_value (V_ j) f + first_variation (V_ j) Dg : R^o))
      @ \oo --> (radon_value V f + first_variation V Dg : R^o).
    apply: (@cvgD R R^o); [exact: converges_f | exact: converges_g].
  have [j hj] := @filter_ex _ _ _ _ (real_cvg_eventually_gt cvg too_large).
  by move: hj; rewrite ltNge cj.
have mass_bound : (V A <= M%:E)%E.
  apply: (extended_real_supremum_least mass_sup)=> a [f [test_f ->]].
  have zero := first_variation_admissible_zero (R:=R) (n:=n) G.
  have h := test_bound _ _ _ test_f zero.
  by move: h; rewrite (first_variation_zero is_V) addr0 -lee_fin.
have finite_mass : V A \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative (varifold_measure is_V) A)).
  exact: le_lt_trans mass_bound (ltry _).
have bound_variation : (total_first_variation V G <= (M-fine (V A))%:E)%E.
  rewrite total_first_variation_open //; apply: ge_ereal_sup=> b [g [Dg [test_g ->]]].
  have mass_other : (V A <= (M-first_variation V Dg)%:E)%E.
    apply: (extended_real_supremum_least mass_sup)=> a [f [test_f ->]].
    have h := test_bound f g Dg test_f test_g.
    rewrite lee_fin; lra.
  have real_bound : fine (V A) <= M - first_variation V Dg.
    by move: mass_other; rewrite -(fineK finite_mass) lee_fin.
  rewrite lee_fin; lra.
have add_bound := leeD (lexx (V A)) bound_variation.
apply: le_trans add_bound _.
by rewrite -(fineK finite_mass) -EFinD addrC subrK.
Qed.

End AllardCompactnessOpenBounds.
