(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    Freezing the form on a small cube preserves the coercive bound
    up to the oscillation of the coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormMetric
  NormRegularity SymmetricForms SymmetricOperatorNorm EuclideanRankOneInner
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP SmoothCompactSet EllipticSystemForms EllipticCoefficientContinuity
  EllipticEnergyComparison EllipticCompactCoefficientEnergy EllipticTestGradient
  EllipticTestExtension CurrentMapDifferential.
From Giusti2003 Require Import ConstantCoefficientCoercivity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FrozenEnergy.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation NR := (fun r : R^o => (`|r|)%R).
Local Notation Form := (S_m H R^o 2).
Local Notation normA := (symmetric_operator_norm GH.1 NR).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : measure_measurable Leb [set x : T | U x].
Variable A : X -> Form.
Variable frozen : Form.
Variables c d : R.
Hypothesis hOsc : forall x, U x -> (normA (frozen-A x)%R <= d%:E)%E.

Lemma giusti_10_1_frozen_diagonal_bound (eta : X -> H) (s b e : R) :
  is_elliptic_gradient_square U eta s ->
  is_elliptic_energy U (fun _ => frozen) eta eta b ->
  is_elliptic_energy U A eta eta e -> c*s <= b -> (c-d)*s <= e.
Proof.
move=> hGrad hFrozen hEnergy hc.
have h := @elliptic_energy_upper_perturbation R m k U hU A (fun _ => frozen) eta
  d e b s hOsc hEnergy hFrozen hGrad.
by rewrite mulrBl lerBlDr; exact: le_trans hc h.
Qed.

Theorem giusti_10_1_frozen_smooth_test (M : R) (theta : X -> Y) :
  0 < c ->
  (forall v w, c*(NX v)^+2*(inner_norm hY w)^+2 <=
    elliptic_form_value frozen (@euclidean_rank_one_hom R m k v w)
      (@euclidean_rank_one_hom R m k v w)) ->
  0 <= M -> (forall x, U x -> (normA (A x) <= M%:E)%E) ->
  is_elliptic_coefficient_continuous NX GH U A ->
  is_elliptic_system_test U theta ->
  let D := @current_map_differential R m k U theta in
  exists s e : R, is_elliptic_gradient_square U D s /\
    is_elliptic_energy U A D D e /\ (c-d)*s <= e.
Proof.
move=> hc hRank hM hBound hA hTheta D.
have [s [b [hGrad [hFrozen hCoercive]]]] :=
  @giusti_5_1_smooth_test_coercivity R m k U frozen c theta hc hRank hTheta.
have [hSmooth [C [hC [hCU hOff]]]] := hTheta.
have hCN := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hC.
change (@compact NT ((fun x : X => x) @` C)) in hCN.
rewrite image_id in hCN.
pose K := @Build_smooth_compact_set R X NX GX U C hCU hCN.
have hCont := @elliptic_gradient_hilbert_continuous R m k U theta (hSmooth 1%N).
have [hOn _] := @elliptic_test_restricted_gradient R m k U theta hTheta.
have hDO x : U x -> ~ C x -> D x = 0.
  move=> hx hxC; rewrite /D -(hOn x hx).
  exact: (@elliptic_test_gradient_support R m k theta C hC hOff x hxC).
have [e hEnergy] := @elliptic_compact_coefficient_energy_exists R m k U K A D D
  M hM hBound hA hCont hCont hDO.
exists s,e; split=> //; split=> //.
exact: (@giusti_10_1_frozen_diagonal_bound D s b e hGrad hFrozen hEnergy hCoercive).
Qed.
End FrozenEnergy.
