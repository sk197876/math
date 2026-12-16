(** Kolasiński, Lemma 9.22, equation (ip:tilt). Use the scalar
    part of 9.4 for the translated multiple point and express its
    derivative bound as the length of the scalar gradient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal bigop.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology FiniteCoordinates Hom InnerMetric
  InnerNorm InnerNormInequalities ApproximateDifferentialUP.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope.
From KolasinskiMenne2017 Require Import ScalarCompositionApproximateDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingDerivativeSlope.
Variables (R : realType) (m l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation G := (@menne_matching_distance R (X l) Q).
Variables (A : set (X m)) (f : X m -> MP) (x : X m).
Variables (b : 'I_Q -> E l) (F : 'I_Q -> Hom (E m) (E l)).
Variable Dk : Hom (E m) R^o.
Local Notation h := (fun z : X m => G (f z) (menne_repeated_point Q (0:X l))).
Local Notation g := ([ffun j : 'I_m => Dk (@coordinate_basis R m j)] : E m).
Local Notation slope := (fine (menne_affine_metric_slope b F 0)).

Theorem mk2_9_22_matching_gradient_le_affine_slope :
  (0 < m)%N -> (0 < Q)%N ->
  menne_approximate_affine_model A f x (menne_affine_multiple_point b F) -> f x=menne_affine_multiple_point b F 0 ->
  has_approximate_differential (fun z : R^o => `|z|) A h x Dk -> N m g <= slope.
Proof.
move=> dim Q0 affine at_x diff_h.
pose height (T : MP) := G T (menne_repeated_point Q (0:X l)).
have lips (S T : MP) : `|height S-height T| <= 1*G S T.
  rewrite mul1r ler_norml; apply/andP; split.
  - rewrite lerNl opprB lerBlDr.
    by move: (menne_matching_distance_triangle T S (menne_repeated_point Q (0:X l))); rewrite [G T S]menne_matching_distance_sym.
  by rewrite lerBlDr; exact: menne_matching_distance_triangle S T (menne_repeated_point Q (0:X l)).
have directional := @kolasinski_menne_7_5_2_scalar_approximate_differential R m l Q A f x height 1
  b F Dk dim Q0 ler01 lips affine at_x diff_h g.
have square : Dk g = (N m g)^+2.
  rewrite -{1}(euclidean_coordinate_expansion g) linear_sum inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> j _; rewrite linearZ /= !ffunE.
rewrite square (ger0_norm (sqr_ge0 _)) mul1r in directional.
case: (eqVneq (N m g) 0)=> [->|nonzero].
  exact: fine_ge0 (andP (menne_affine_metric_slope_hilbert_upper _ _ _)).1.
have positive : 0 < N m g by rewrite lt_def nonzero inner_norm_nonnegative.
by rewrite expr2 ler_pM2r in directional.
Qed.

End DecayMatchingDerivativeSlope.
