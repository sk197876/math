(** Isakov (1987), proof of Theorem 2, pp. 284–285. Combine
    the Lusin compact set, density points and uniform Taylor
    comparisons to obtain the compact Whitney field. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities FiniteCoordinates Hom
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner HilbertFormCompactness MeasureUP MeasureBasic MeasureSplit MeasureRestriction
  RadonMeasureUP RadonBorelRegularity RadonCompactApproximation ExtendedRealBounds
  MetricDensities PartialFunctionUP SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomialTuples
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormHigherDifferentialUP
  NormHigherSymmetricFormUP PolynomialTaylor WhitneyModulusUP WhitneyExtension.
From Federer Require Import RealPower RealPowerContinuity.
From Isakov1987 Require Import ApproximateJet CompactApproximateJet CompactDensityPoints UniformTaylorGoodSet
  PolynomialJet JetWhitneyCondition.

From Isakov1987 Require Import HolderApproximateJet HolderCompactJetSelection HolderUniformGoodSet
  HolderWhitneyCondition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderCompactWhitneyJet.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation LR := (@euclidean_lebesgue_radon R n).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation hZ i := (ContinuousMultilinear.laws i (hN n) (hN m)).
Local Notation M := (symmetric_multi_index n).
Variables (A : set X) (f : M -> E -> Y) (alpha : R).
Local Notation g := (@isakov_1_extended_coefficients R n m r A f).
Local Notation P := (@isakov_1_jet_polynomial R n m r g).

Local Notation modulus := (@whitney_modulus R n Y (N m) r P).

Theorem isakov_1987_theorem_2_compact_holder_whitney_jet (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E -> 0 < alpha ->
  @isakov_1987_approximate_holder_remainder_jet R n m r A f alpha -> 0 < epsilon ->
  exists (K : set X) (J delta : R),
    compact K /\ K `<=` A /\ (L (A `\` K) < epsilon%:E)%E /\ 0 < J /\ 0 < delta /\
    is_whitney_jet_family (N m) r P K /\
    forall S, S `<=` K -> forall t, 0 < t < delta -> (modulus S t <= (J*real_power t alpha)%:E)%E.
Proof.
move=> measured_A finite_A alpha0 approx eps0.
have quarter0 : 0 < epsilon/4 by rewrite divr_gt0 ?ltr0n.
have two_quarters : epsilon/4+epsilon/4 = epsilon/2 by field.
have [C [compact_C C_A loss_C continuous_C approximation_C]] :=
  @isakov_2_compact_holder_jet_selection R n m r A f alpha (epsilon/4) measured_A finite_A approx quarter0.
have closed_C := compact_closed (radon_hausdorff LR) compact_C.
have measured_C := @radon_compact_measurable R X L LM LR C compact_C.
have [D [D_C measured_D mass_D density_D]] := @isakov_1_compact_density_points R n C compact_C.
have [eta [eta0 whitney]] := @isakov_2_uniform_sets_holder_whitney_condition R n m r C g alpha alpha0.
have fin S : S `<=` A -> L S \is a fin_num.
  move=> S_A; rewrite ge0_fin_numE; last exact: (@measure_nonnegative R X L LM S).
  exact: le_lt_trans (measure_mono LM S_A) finite_A.
have add_mass S : measure_measurable L S -> S `<=` A -> fine (L A) = fine (L S)+fine (L (A `\` S)).
  move=> measured_S S_A.
  have split_A := measured_S A.
  have difference_A : A `\` S `<=` A by move=> x [].
  rewrite (setIidr S_A) in split_A.
  by rewrite split_A (fineD (fin _ S_A) (fin _ difference_A)).
pose cutoff_mass := fine (L A)-epsilon/2.
have cutoff_small : (cutoff_mass%:E < L D < +oo)%E.
  rewrite mass_D; apply/andP; split.
  - have subset_difference : A `\` C `<=` A by move=> x [].
    rewrite -(fineK (fin _ C_A)) lte_fin /cutoff_mass (add_mass C measured_C C_A).
    have loss := loss_C.
    rewrite -(fineK (fin _ subset_difference)) lte_fin in loss.
    by rewrite -two_quarters; lra.
  - exact: le_lt_trans (measure_mono LM C_A) finite_A.
have density_holder x : D x -> exists b : R, 0<b /\
    partial_function_graph (metric_density n (measure_restrict L ((A `\` [set x]) `&`
      [set y : X | b*((N n (y-x))^+r*real_power `|N n (y-x)| alpha) <
        N m (g (symmetric_multi_zero n) y-@isakov_1_taylor_polynomial R n m r g (symmetric_multi_zero n) x y)]))) x 0%E.
  move=> Dx.
  have [b [b0 at_x]] := approximation_C x (D_C x Dx).
  exists b; split; first exact b0.
  have same :
      [set y : X | b*((N n (y-x))^+r*real_power `|N n (y-x)| alpha) <
        N m (g (symmetric_multi_zero n) y-@isakov_1_taylor_polynomial R n m r g (symmetric_multi_zero n) x y)] =
      [set y : X | b*((N n (y-x))^+r*real_power (N n (y-x)) alpha) <
        N m (g (symmetric_multi_zero n) y-@isakov_1_taylor_polynomial R n m r g (symmetric_multi_zero n) x y)].
    by apply/seteqP; split=> y; rewrite /mkset /= ger0_norm ?inner_norm_nonnegative.
  by rewrite same.
have [F [b [delta [measured_F [F_D [large_F [b0 [delta0 uniform]]]]]]]] :=
  @isakov_2_uniform_holder_good_set R n m r A C D g alpha eta cutoff_mass%:E alpha0 eta0 closed_C measured_D cutoff_small
    D_C C_A continuous_C density_D density_holder.
have F_C := subset_trans F_D D_C.
have F_A := subset_trans F_C C_A.
have finite_F := le_lt_trans (measure_mono LM F_A) finite_A.
have [K [compact_K [K_F loss_F]]] := @radon_compact_approximation R X L LM LR F (epsilon/4)
  measured_F finite_F quarter0.
have K_A := subset_trans K_F F_A.
have [J [J0 cap]] := whitney F b delta F_C b0 delta0 uniform.
have cap_K S : S `<=` K -> forall t, 0 < t < delta -> (modulus S t <= (J*real_power t alpha)%:E)%E.
  by move=> S_K; exact: cap S (subset_trans S_K K_F).
have jet_K : is_whitney_jet_family (N m) r P K.
  split; first exact: compact_closed (radon_hausdorff LR) compact_K.
  split; first by move=> a _; exact: isakov_1_jet_polynomial_degree.
  move=> S S_K _ e e0.
  have eJ : 0 < e/J by rewrite divr_gt0.
  have [d d0 small] := @real_power_local_bound R 0 alpha (e/J) (lexx 0) alpha0 eJ.
  pose radius := Num.min delta d/2.
  have min0 : 0 < Num.min delta d by rewrite lt_min delta0 d0.
  have radius_lt : radius < Num.min delta d by rewrite /radius ltr_pdivrMr ?ltr0n //; lra.
  exists radius; split; first by rewrite /radius divr_gt0 ?ltr0n.
  move=> t t0 tr.
  have min_delta : Num.min delta d<=delta by rewrite ge_min lexx.
  have min_d : Num.min delta d<=d by rewrite ge_min lexx orbT.
  have near := lt_le_trans (le_lt_trans tr radius_lt) min_delta.
  have td := lt_le_trans (le_lt_trans tr radius_lt) min_d.
  apply: le_trans (cap_K S S_K t (andb_true_intro (conj t0 near))) _.
  have size : `|0-t|<d by rewrite sub0r normrN (ger0_norm (ltW t0)).
  have power_small := small t (ltW t0) size.
  rewrite real_power_zero_base ?gt_eqF // sub0r normrN (ger0_norm (real_power_nonnegative _ _)) in power_small.
  by rewrite lee_fin mulrC -ler_pdivlMr //; exact: ltW power_small.
exists K,J,delta; split; first exact compact_K.
split; first exact K_A.
suff loss_K : (L (A `\` K) < epsilon%:E)%E by repeat first [assumption | split].
have complement_F : A `\` F `<=` A by move=> x [].
have loss : (L (A `\` F) <= (epsilon/2)%:E)%E.
  rewrite -(fineK (fin _ complement_F)) lee_fin.
  rewrite -(fineK (fin _ F_A)) lte_fin /cutoff_mass (add_mass F measured_F F_A) in large_F.
  lra.
have cover : A `\` K `<=` (A `\` F) `|` (F `\` K).
  by move=> x [Ax outside]; case: (pselect (F x))=> Fx; [right|left]; split.
apply: le_lt_trans (@measure_binary_cover R X L LM _ _ _ cover) _.
apply: le_lt_trans (leeD loss (ltW loss_F)) _.
by rewrite -EFinD lte_fin -two_quarters; lra.
Qed.

End HolderCompactWhitneyJet.
