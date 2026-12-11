(** Allard (1972), proof of 4.6(3), p. 438. Turn the
    equality of distributions on smooth tests into equality
    on compact sets by shrinking smooth neighbourhoods. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormRegularity NormOpenDomainLaws NormDifferentialUP
  NormClassZeroTopology NormBoundedLinearTopology ScalarNormExtendedEmbedding SmoothCompactSet
  SmoothCompactCutoffUP SmoothCompactShrinkingCutoffs CompactSupportFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothCompactIndicators.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation N := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation X := (real_norm_metric_space hN).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).

Theorem allard_smooth_compact_indicators (U K : set X) :
  open U -> compact K -> K `<=` U ->
  exists chi : nat -> X -> R^o,
    [ /\ (forall i, norm_class_all_orders hN hS setT (chi i) /\
      compactly_supported_continuous_functions (chi i) /\ real_function_support (chi i) `<=` U),
      (forall i x, 0 <= chi i x <= 1),
      (forall i x, K x -> chi i x = 1) &
      forall x, ~ K x -> exists j, forall i, (j <= i)%N -> chi i x = 0 ].
Proof.
move=> open_U compact_K K_U.
have inside_U x : U x -> norm_domain_interior N U x.
  move=> hx; exact: ((@norm_domain_interior_neighbourhood R E N hN U x).2 (open_nbhs_nbhs (conj open_U hx))).
pose C := @Build_smooth_compact_set R E N hN U K K_U compact_K.
have [chi [spec [bounds eventual]]] := @smooth_compact_shrinking_cutoffs_exists R E N hN k
  (@coordinate_basis R k) (@coordinate_basisP R k) U inside_U C.
exists chi; split.
- move=> i; have smooth_i := smooth_cutoff_class (spec i).
  split; first exact: smooth_i.
  split; last exact: smooth_cutoff_support_in_domain (spec i).
  split; last exact: smooth_cutoff_compact (spec i).
  move=> x.
  have cont := @norm_class_zero_continuous_at R E R^o N NS hN hS setT (chi i) x
    (norm_class_continuous (smooth_i 0%N)) Logic.I.
  exact: continuous_comp cont (@scalar_norm_real_identity_continuous R (chi i x)).
- exact: bounds.
- move=> i x inside.
  have [W [_ [K_W values]]] := smooth_cutoff_neighbourhood_plateau (spec i).
  exact: values _ (K_W _ inside).
- exact: eventual.
Qed.

End SmoothCompactIndicators.
