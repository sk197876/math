(** Santilli (2019), Theorem 2.12 for 0 < alpha < 1 on a
    finite-measure domain, p. 1022. Select the Taylor field
    using Theorem 2.11, and apply Isakov's Theorem 2 with
    a sequence of positive measure tolerances tending to zero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic SymmetricMultiIndices
  PolynomialFunctions ContinuousMultilinearUP ContinuousMultilinearSealed
  NormClassHigherUP NormHigherDifferentialUP ExtendedRealBounds.
From Isakov1987 Require Import HolderWhitneyExtension HolderFiniteJetExtension.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ChosenHolderJet CoordinateTaylorJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountableHolderAgreement.
Variables (R : realType) (m l k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Local Notation XY := (inner_metric_space (IP l)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation zero := (symmetric_multi_zero m).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y (N m) (N l) (hN m) (hN l)).
Variables (A : set X) (f : X -> XY) (alpha : R).

Theorem santilli_2_12_countable_holder_agreement :
  (0 < m)%N -> (0 < l)%N -> 0 < alpha < 1 ->
  measure_measurable L A -> (L A < +oo)%E ->
  is_measure_measurable_function (measure_restrict L A) (partial_function_total f) ->
  (forall x, A x -> @santilli_2_3_approximately_differentiable R m l A f x k alpha) ->
  exists (g : nat -> X -> XY) (D : nat -> X -> Z k),
    (forall j, norm_class_higher (N m) (N l) (fun i => ev i) (fun i => ZN i) setT (g j) k) /\
    (forall j x, has_norm_higher_differential (N m) (fun i => ev i) (fun i => ZN i) setT (g j) k x (D j x)) /\
    (forall j, @isakov_2_holder_top_field R m (fun i => Z i) (fun i => ZN i) k (D j) alpha) /\
    L (A `\` (\bigcup_j [set x | g j x=f x]))=0%E.
Proof.
move=> m0 l0 /[dup] alpha_range /andP[alpha0 alpha1] measured_A finite_A measurable_f approx.
have model x : exists Q : PolynomialFunction E Y, A x ->
    @santilli_2_3_polynomial_candidate R m l A f x k alpha Q.
  case: (pselect (A x))=> Ax.
  - have [_ [_ [_ [_ [Q valid]]]]] := approx x Ax.
    by exists Q.
  exists 0=> Ax'; exact: False_rect _ (Ax Ax').
have [Q candidates] := choice model.
have dense x : A x -> @santilli_2_3_density_zero R m (~` A) x.
  by move=> Ax; exact: (approx x Ax).2.2.2.1.
pose jet b x := santilli_taylor_coordinate (Q x) x b.
have admissible := @santilli_2_12_chosen_holder_jet R m l k A f alpha Q
  m0 l0 (andb_true_intro (conj alpha0 (ltW alpha1))) measurable_f dense candidates.
pose epsilon j := ((j.+1%:R:R)^-1).
have eps_positive j : 0 < epsilon j by rewrite /epsilon invr_gt0 ltr0n.
have extension j := @isakov_1987_theorem_2_holder_agreement R m l k A jet alpha (epsilon j)
  measured_A finite_A alpha_range admissible (eps_positive j).
have [K choose_u] := choice extension.
have [g choose_D] := choice choose_u.
have [D properties] := choice choose_D.
exists g,D; split; first by move=> j; exact: (properties j).2.2.2.1.
split; first by move=> j; exact: (properties j).2.2.2.2.1.
split; first by move=> j; exact: (properties j).2.2.2.2.2.1.
pose remainder := A `\` (\bigcup_j [set x | g j x=f x]).
have small j : (L remainder < (epsilon j)%:E)%E.
  apply: le_lt_trans _ (properties j).2.2.1.
  apply: (@measure_mono R X L LM)=> x [Ax excluded]; split; first exact Ax.
  move=> Kx; apply: excluded.
  exists j=> //.
  have agrees := (properties j).2.2.2.2.2.2 x Kx.
  by rewrite /mkset /= agrees /jet santilli_taylor_value_coordinate (candidates x Ax).2.1.
apply/eqP; rewrite eq_le (measure_nonnegative LM) andbT.
apply/lee_addgt0Pr=> tolerance tolerance0; rewrite add0e.
pose j := Num.bound tolerance^-1.
have inv_pos : 0 < tolerance^-1 by rewrite invr_gt0.
have lower : tolerance^-1 < j.+1%:R.
  apply: lt_le_trans (archi_boundP (ltW inv_pos)) _.
  by rewrite ler_nat leqnSn.
have j0 : 0 < (j.+1%:R:R) by rewrite ltr0n.
have small_eps : epsilon j < tolerance by rewrite /epsilon -[tolerance]invrK (@ltf_pV2 R _ _ j0 inv_pos).
apply: le_trans (ltW (small j)) _.
by rewrite lee_fin; exact: ltW small_eps.
Qed.

End CountableHolderAgreement.
