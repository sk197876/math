(** Allard (1972), proof of 5.1(1), pp. 443–445.
    Choose a smooth compact cutoff that equals one near the
    ball of interest. Its first differential is uniformly
    bounded on the unit ball of vectors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps EuclideanCoordinateMetric EuclideanCoordinateTopology
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom
  NormRegularity NormOpenDomainLaws NormDifferentialUP NormClassOneUP NormClassOneDirectionalField
  NormClassZeroTopology NormBoundedLinearTopology ScalarNormExtendedEmbedding EuclideanDistributionMeasureContext
  SmoothCompactSet SmoothCompactCutoffUP SmoothCompactShrinkingCutoffs
  CompactSupportFunctionUP CompactSupportUniformBound RealMetricBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialSmoothLocalisation.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation F := (real_norm_metric_space hN).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).

Theorem allard_radial_smooth_localisation (G C : set X) :
  open G -> compact C -> C `<=` G ->
  exists (chi : X -> R^o) (Dchi : X -> Hom E R^o) (H K : set X) (M : R),
    [ /\ (open H /\ C `<=` H /\ forall x, H x -> chi x = 1),
      (compact K /\ K `<=` G /\ forall x, ~ K x -> chi x = 0 /\ Dchi x = 0),
      (continuous (chi : X -> S) /\ forall x, 0 <= chi x <= 1),
      (norm_class_all_orders hN hS setT chi /\
        forall x, has_norm_differential N abs setT chi x (Dchi x)) &
      0 <= M /\ forall x v, N v <= 1 -> `|Dchi x v| <= M ].
Proof.
move=> open_G compact_C C_G.
have norm_to_inner := @euclidean_distribution_norm_to_inner R n.
have inner_to_norm := @euclidean_distribution_inner_to_norm R n.
have g_open_F : @open F G := (continuousP (fun x : F => (x : X))).1 norm_to_inner G open_G.
have c_compact_F : @compact F C.
  have h := continuous_compact (continuous_subspaceT inner_to_norm) compact_C.
  by rewrite image_id in h.
have interior_G x : G x -> norm_domain_interior N G x.
  by move=> hx; apply: (norm_domain_interior_neighbourhood hN G x).2; exact: open_nbhs_nbhs (conj g_open_F hx).
pose C0 := @Build_smooth_compact_set R E N hN G C C_G c_compact_F.
have [fn [spec [bounds _]]] := @smooth_compact_shrinking_cutoffs_exists R E N hN n
  (@coordinate_basis R n) (@coordinate_basisP R n) G interior_G C0.
pose chi := fn 0%N.
pose K := @real_function_support R F chi.
have compact_K := smooth_cutoff_compact (spec 0%N).
have K_G := smooth_cutoff_support_in_domain (spec 0%N).
have [H [open_H [C_H values_H]]] := smooth_cutoff_neighbourhood_plateau (spec 0%N).
have H_open_X : @open X H := (continuousP (fun x : X => (x : F))).1 inner_to_norm H open_H.
have K_compact_X : @compact X K.
  have h := continuous_compact (continuous_subspaceT norm_to_inner) compact_K.
  by rewrite image_id in h.
have smooth_chi := smooth_cutoff_class (spec 0%N).
have [Dchi class_D] := (@norm_class_firstP R E R^o N abs hN hS setT chi).1 (smooth_chi 1%N).
have exact_D x := norm_class_one_differential class_D (Logic.I : setT x).
have cont_chi_F : continuous (chi : F -> S).
  move=> x.
  have h := @norm_class_zero_continuous_at R E R^o N abs hN hS setT chi x
    (norm_class_continuous (smooth_chi 0%N)) Logic.I.
  exact: continuous_comp h (@scalar_norm_real_identity_continuous R (chi x)).
have cont_chi_X : continuous (chi : X -> S).
  move=> x; exact: continuous_comp (@inner_to_norm x) (@cont_chi_F x).
have off_chi x : ~ K x -> chi x = 0 := @real_function_zero_off_support R F chi x.
pose support_data := @Build_smooth_compact_set R E N hN setT K (subsetT _) compact_K.
have off_Dchi := @norm_differential_zero_off_compact R E R^o N abs hN hS support_data chi Dchi off_chi exact_D.
have coordinate_bound (i : 'I_n) : exists B : R, 0 <= B /\ forall x : F,
    `|Dchi x (coordinate_basis R i)| <= B.
  pose value (x : F) := Dchi x (coordinate_basis R i).
  have norm_continuous := @norm_class_one_directional_continuous R E R^o N abs hN hS setT chi Dchi
    (coordinate_basis R i) class_D.
  have K_value : compactly_supported_continuous_functions value.
    split.
    - move=> x; exact: continuous_comp
        (@norm_class_zero_continuous_at R E R^o N abs hN hS setT value x norm_continuous Logic.I)
        (@scalar_norm_real_identity_continuous R (value x)).
    - apply: (@real_function_compact_support_in_closed_set R F value K compact_K
        (compact_closed (@metric_hausdorff R F) compact_K))=> x outside.
      by rewrite /value (off_Dchi x outside) hom_zeroE.
  exact: compact_support_uniform_bound K_value.
have [B bounds_B] := choice coordinate_bound.
pose M := \sum_(i : 'I_n) B i.
have M0 : 0 <= M by exact: sumr_ge0 (fun i _ => (bounds_B i).1).
exists chi, Dchi, H, K, M; split.
- by split.
- split; first exact: K_compact_X.
  split; first exact: K_G.
  by move=> x outside; split; [exact: off_chi | exact: off_Dchi].
- split; first exact: cont_chi_X.
  exact: bounds 0%N.
- by split.
- split; first exact: M0.
  move=> x v v1.
  rewrite -{1}(euclidean_coordinate_expansion v) linear_sum.
  apply: le_trans (ler_norm_sum _ _ _) _.
  apply: ler_sum=> i _.
  rewrite linearZ; change (`|v i * Dchi x (coordinate_basis R i)| <= B i).
  rewrite normrM -[leRHS]mul1r.
  have vi1 : `|v i| <= 1 := le_trans (@euclidean_coordinate_norm_bound R n i v) v1.
  exact: ler_pM (normr_ge0 _) (normr_ge0 _) vi1 ((bounds_B i).2 x).
Qed.

End RadialSmoothLocalisation.
