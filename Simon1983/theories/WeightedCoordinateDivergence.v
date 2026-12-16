(** Simon (1983), Section 7, pp. 42–43. In a manifold chart,
    the tangential divergence is the divergence of the coordinate
    field multiplied by the area Jacobian, divided by that Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear LinearBasis FiniteDualDimension Annihilator
  TraceDefinition GrassmannAbbreviations
  FiniteCoordinates EuclideanLinearMaps EuclideanInnerProduct InnerNorm HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialScalarProduct NormHigherCurveDerivativeUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedCoordinateDivergence.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation e := (@coordinate_basis R m).
Local Notation b := (@coordinate_basisP R m).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _ e b).

Lemma simon_7_1_trace_scalar_vector_product (c : R) (u : E)
    (L : Hom E R^o) (M : Hom E E) :
  tr (scalar_vector_product_linear_term c u L M) = L u + c * tr M.
Proof.
have rank_one_trace : tr (hom_comp (scalar_coefficient_linear_map u) L) = L u.
  rewrite trace_HomE.
  have at_basis i : dual_basis b i (hom_comp (scalar_coefficient_linear_map u) L (e i)) =
      (dual_basis b i u : R) * L (e i).
    rewrite hom_compE.
    change (dual_basis b i ((L (e i) : R) *: u) = (dual_basis b i u : R) * L (e i)).
    by rewrite (linZ (hom_linear (dual_basis b i))) /= mulrC.
  transitivity (\sum_i (dual_basis b i u : R) * L (e i)).
    by apply: eq_bigr => i _; exact: at_basis.
  rewrite {2}(basis_vector_expansion b u).
  rewrite (big_morph L (linD (hom_linear L)) (lin0 (hom_linear L))).
  apply: eq_bigr => i _.
  by rewrite (linZ (hom_linear L)).
by rewrite /scalar_vector_product_linear_term linearD rank_one_trace linearZ.
Qed.

Theorem simon_7_1_weighted_coordinate_differential (A : set E)
    (J : E -> R) (u : E -> E) (x : E) (L : Hom E R^o) (M : Hom E E) :
  has_norm_differential N abs A J x L ->
  has_norm_differential N N A u x M ->
  exists D : Hom E E,
    has_norm_differential N N A (fun y => J y *: u y) x D /\
    tr D = L (u x) + J x * tr M.
Proof.
move=> diff_J diff_u.
exists (scalar_vector_product_linear_term (J x) (u x) L M); split.
- exact: (@norm_differential_scalar_product R E E N N hN hN A J u x L M diff_J diff_u).
- exact: simon_7_1_trace_scalar_vector_product.
Qed.

End WeightedCoordinateDivergence.
